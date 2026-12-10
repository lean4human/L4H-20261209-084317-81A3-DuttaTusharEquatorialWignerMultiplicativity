import Mathlib

open scoped Kronecker ComplexOrder

abbrev DuttaTusharWigner.QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev DuttaTusharWigner.TwoQubitMatrix := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
abbrev DuttaTusharWigner.PhasePoint := Fin 2 × Fin 2

inductive DuttaTusharWigner.PauliLabel
  | I | X | Y | Z

noncomputable def DuttaTusharWigner.pauliX : DuttaTusharWigner.QubitMatrix := !![0, 1; 1, 0]
noncomputable def DuttaTusharWigner.pauliZ : DuttaTusharWigner.QubitMatrix := !![1, 0; 0, -1]

noncomputable def DuttaTusharWigner.pauliMatrix : DuttaTusharWigner.PauliLabel → DuttaTusharWigner.QubitMatrix
  | .I => 1
  | .X => DuttaTusharWigner.pauliX
  | .Y => Complex.I • (DuttaTusharWigner.pauliX * DuttaTusharWigner.pauliZ)
  | .Z => DuttaTusharWigner.pauliZ

noncomputable def DuttaTusharWigner.pauliOne : Set DuttaTusharWigner.QubitMatrix :=
  {P | ∃ c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ), ∃ p,
    P = c • DuttaTusharWigner.pauliMatrix p}

noncomputable def DuttaTusharWigner.pauliTwo : Set DuttaTusharWigner.TwoQubitMatrix :=
  {P | ∃ c ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ), ∃ p q,
    P = c • (DuttaTusharWigner.pauliMatrix p ⊗ₖ DuttaTusharWigner.pauliMatrix q)}

noncomputable def DuttaTusharWigner.IsDensity (ρ : DuttaTusharWigner.QubitMatrix) : Prop :=
  ρ.PosSemidef ∧ Matrix.trace ρ = 1

noncomputable def DuttaTusharWigner.zExpectation (ρ : DuttaTusharWigner.QubitMatrix) : ℝ := (ρ * DuttaTusharWigner.pauliZ).trace.re

/-- The Wootters phase-point operator at `(q, p)`. -/
noncomputable def DuttaTusharWigner.phasePoint (a : DuttaTusharWigner.PhasePoint) : DuttaTusharWigner.QubitMatrix :=
  (1 / 2 : ℂ) • (1 + ((-1 : ℂ) ^ (a.2 : ℕ)) • DuttaTusharWigner.pauliMatrix .X +
    ((-1 : ℂ) ^ ((a.1 : ℕ) + (a.2 : ℕ))) • DuttaTusharWigner.pauliMatrix .Y +
    ((-1 : ℂ) ^ (a.1 : ℕ)) • DuttaTusharWigner.pauliMatrix .Z)

noncomputable def DuttaTusharWigner.phasePointTwo (a : DuttaTusharWigner.PhasePoint × DuttaTusharWigner.PhasePoint) : DuttaTusharWigner.TwoQubitMatrix :=
  DuttaTusharWigner.phasePoint a.1 ⊗ₖ DuttaTusharWigner.phasePoint a.2

noncomputable def DuttaTusharWigner.wigner {ι α : Type*} [Fintype ι]
    (A : α → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) : α → ℝ :=
  fun a => (ρ * A a).trace.re / Fintype.card ι

/-- Pure stabilizer projectors from the common +1 eigenray of a Pauli subgroup. -/
noncomputable def DuttaTusharWigner.stabilizers {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Set (Matrix ι ι ℂ)) : Set (Matrix ι ι ℂ) :=
  {ρ | ∃ (S : Subgroup (Matrix.unitaryGroup ι ℂ)) (ψ : ι → ℂ),
    (∀ g : S, (g.val.val : Matrix ι ι ℂ) ∈ P) ∧
    Nat.card S = Fintype.card ι ∧
    (∀ g h : S, g * h = h * g) ∧
    (∑ i, ‖ψ i‖ ^ 2) = 1 ∧
    (∀ v : ι → ℂ, (∀ g : S, Matrix.mulVec (g.val.val : Matrix ι ι ℂ) v = v) ↔
      ∃ c : ℂ, v = c • ψ) ∧
    ρ = Matrix.vecMulVec ψ (star ψ)}

noncomputable def DuttaTusharWigner.wignerDistance {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (A : α → Matrix ι ι ℂ) (P : Set (Matrix ι ι ℂ)) (ρ : Matrix ι ι ℂ) : ℝ :=
  Metric.infDist (WithLp.toLp 1 (DuttaTusharWigner.wigner A ρ))
    (WithLp.toLp 1 '' convexHull ℝ (DuttaTusharWigner.wigner A '' DuttaTusharWigner.stabilizers P))

noncomputable def DuttaTusharWigner.COne (ρ : DuttaTusharWigner.QubitMatrix) : ℝ := DuttaTusharWigner.wignerDistance DuttaTusharWigner.phasePoint DuttaTusharWigner.pauliOne ρ

noncomputable def DuttaTusharWigner.CTwo (ρ : DuttaTusharWigner.TwoQubitMatrix) : ℝ := DuttaTusharWigner.wignerDistance DuttaTusharWigner.phasePointTwo DuttaTusharWigner.pauliTwo ρ

/-- Dutta and Tushar, arXiv:2603.20792v3, Conjecture 5.6. -/
def wishpool_target_prop : Prop :=
  ∀ ρ σ : DuttaTusharWigner.QubitMatrix,
    DuttaTusharWigner.IsDensity ρ → DuttaTusharWigner.IsDensity σ → DuttaTusharWigner.zExpectation ρ = 0 → DuttaTusharWigner.zExpectation σ = 0 →
      DuttaTusharWigner.CTwo (ρ ⊗ₖ σ) = DuttaTusharWigner.COne ρ + DuttaTusharWigner.COne σ + DuttaTusharWigner.COne ρ * DuttaTusharWigner.COne σ
