-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Quantum.Magic.QubitWignerDistanceTensorRules

open scoped Kronecker ComplexOrder
open DuttaTusharWigner (PauliLabel QubitMatrix TwoQubitMatrix)
open D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence (Pauli pauliMatrix)
open D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence (pauliSet)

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

private theorem pauliTwo_eq : DuttaTusharWigner.pauliTwo =
    D5.S3.Quantum.Magic.WignerDistanceMinimum.pauliTwo := by
  ext P
  constructor
  · rintro ⟨c, hc, p, q, rfl⟩
    exact ⟨c, hc, upstreamLabel p, upstreamLabel q, by simp only [upstreamLabel_matrix]⟩
  · rintro ⟨c, hc, p, q, rfl⟩
    exact ⟨c, hc, targetLabel p, targetLabel q, by simp only [targetLabel_matrix]⟩

open D5.S3.Quantum.Magic.WignerDistanceMinimum in
private theorem cOne_eq (ρ : QubitMatrix) : DuttaTusharWigner.COne ρ = COne ρ := by
  change
    DuttaTusharWigner.wignerDistance DuttaTusharWigner.phasePoint DuttaTusharWigner.pauliOne ρ =
    DuttaTusharWigner.wignerDistance DuttaTusharWigner.phasePoint pauliSet ρ
  rw [pauliOne_eq]

open D5.S3.Quantum.Magic.WignerDistanceMinimum in
private theorem cTwo_eq (ρ : TwoQubitMatrix) : DuttaTusharWigner.CTwo ρ = CTwo ρ := by
  change
    DuttaTusharWigner.wignerDistance DuttaTusharWigner.phasePointTwo DuttaTusharWigner.pauliTwo ρ =
    DuttaTusharWigner.wignerDistance DuttaTusharWigner.phasePointTwo pauliTwo ρ
  rw [pauliTwo_eq]

theorem wishpool_solution : wishpool_target_prop := by
  intro ρ σ hρ hσ hzρ hzσ
  simpa only [cOne_eq, cTwo_eq] using
    D5.S3.Quantum.Magic.QubitWignerDistanceTensorRules.resultEquatorial ρ σ hρ hσ hzρ hzσ
