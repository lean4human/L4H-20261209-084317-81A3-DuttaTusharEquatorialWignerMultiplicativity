-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Quantum.Magic.QubitWignerDistanceTensorRules

open scoped Kronecker ComplexOrder
open DuttaTusharWigner (PauliLabel QubitMatrix TwoQubitMatrix)
open D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence (Pauli pauliMatrix)
open D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence (pauliSet)
open D5.S3.QuantumChannels.CoPRelativeQuantumnessRefutation (IsDensity)
open D5.S3.Quantum.Magic.WignerDistanceMinimum
  (phasePoint phasePointTwo Wigner WignerOne WignerTwo pauliTwo Stab Wfree COne CTwo)
open D5.S3.Quantum.Magic.QubitWignerDistanceTensorRules
  (bloch claimEquatorial resultEquatorial)

private def upstreamLabel : PauliLabel → Pauli
  | .I => .I
  | .X => .X
  | .Y => .Y
  | .Z => .Z

private def targetLabel : Pauli → PauliLabel
  | .I => .I
  | .X => .X
  | .Y => .Y
  | .Z => .Z

private theorem upstreamLabel_matrix (p : PauliLabel) :
    pauliMatrix (upstreamLabel p) = DuttaTusharWigner.pauliMatrix p := by
  cases p <;> rfl

private theorem targetLabel_matrix (p : Pauli) :
    DuttaTusharWigner.pauliMatrix (targetLabel p) = pauliMatrix p := by
  cases p <;> rfl

private theorem pauliOne_eq : DuttaTusharWigner.pauliOne = pauliSet := by
  ext P
  constructor
  · rintro ⟨c, hc, p, rfl⟩
    exact ⟨c, hc, upstreamLabel p, by rw [upstreamLabel_matrix]⟩
  · rintro ⟨c, hc, p, rfl⟩
    exact ⟨c, hc, targetLabel p, by rw [targetLabel_matrix]⟩

private theorem pauliTwo_eq : DuttaTusharWigner.pauliTwo = pauliTwo := by
  ext P
  constructor
  · rintro ⟨c, hc, p, q, rfl⟩
    exact ⟨c, hc, upstreamLabel p, upstreamLabel q, by simp only [upstreamLabel_matrix]⟩
  · rintro ⟨c, hc, p, q, rfl⟩
    exact ⟨c, hc, targetLabel p, targetLabel q, by simp only [targetLabel_matrix]⟩

private theorem phasePoint_eq : DuttaTusharWigner.phasePoint = phasePoint := by
  funext a
  rfl

private theorem phasePointTwo_eq : DuttaTusharWigner.phasePointTwo = phasePointTwo := by
  funext a
  unfold DuttaTusharWigner.phasePointTwo phasePointTwo
  rw [phasePoint_eq]

private theorem wigner_eq {ι α : Type*} [Fintype ι] (A : α → Matrix ι ι ℂ) :
    DuttaTusharWigner.wigner A = Wigner A := rfl

private theorem stabilizers_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Set (Matrix ι ι ℂ)) :
    DuttaTusharWigner.stabilizers P = Stab P := rfl

private theorem cOne_eq (ρ : QubitMatrix) : DuttaTusharWigner.COne ρ = COne ρ := by
  unfold DuttaTusharWigner.COne DuttaTusharWigner.wignerDistance COne WignerOne Wfree
  rw [phasePoint_eq, pauliOne_eq, wigner_eq phasePoint, stabilizers_eq pauliSet]

private theorem cTwo_eq (ρ : TwoQubitMatrix) : DuttaTusharWigner.CTwo ρ = CTwo ρ := by
  unfold DuttaTusharWigner.CTwo DuttaTusharWigner.wignerDistance CTwo WignerTwo Wfree
  rw [phasePointTwo_eq, pauliTwo_eq, wigner_eq phasePointTwo, stabilizers_eq pauliTwo]

private theorem density_eq (ρ : QubitMatrix) :
    DuttaTusharWigner.IsDensity ρ = IsDensity ρ := rfl

private theorem zExpectation_eq (ρ : QubitMatrix) :
    DuttaTusharWigner.zExpectation ρ = bloch ρ .Z := rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro ρ σ hρ hσ hzρ hzσ
  rw [density_eq ρ] at hρ
  rw [density_eq σ] at hσ
  rw [zExpectation_eq ρ] at hzρ
  rw [zExpectation_eq σ] at hzσ
  rw [cTwo_eq (ρ ⊗ₖ σ), cOne_eq ρ, cOne_eq σ]
  have equatorial := resultEquatorial
  unfold claimEquatorial at equatorial
  exact equatorial ρ σ hρ hσ hzρ hzσ
