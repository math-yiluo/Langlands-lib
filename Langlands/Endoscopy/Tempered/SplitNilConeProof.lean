import Langlands.Endoscopy.Tempered.SplitNilConeStatement
import Langlands.Endoscopy.Tempered.SplitFiniteConeProof
import Langlands.Endoscopy.Tempered.SplitNilFiniteProof
import Langlands.Endoscopy.Tempered.SplitNilConvergenceProof

/-! # The finite cone of split nilpotent orbital distributions -/

noncomputable section
namespace Langlands.Endoscopy.SplitBC
universe i

/-- Apply finiteness and convergence to the lower nilpotent terms. -/
theorem splitNilCone : SplitNilConeStatement.{i} := by
  intro p _ K T F b n G Y X hx H _ _ _ _ _ _ _ _ _ _ dg _ _ dh _ _ ν hν
  let _ := T.topology
  let _ := T.valuativeRel
  let _ := T.localField
  let _ : CharZero F := Algebra.charZero_of_charZero (Padic p) K.Carrier
  exact splitFiniteCone T b n X hx dg dh ν hν
    (NilCone.lower_finite (splitNilFinite F b n))
    (fun z hz => splitNilConvergence T b n dg z ⟨size b n - 1, hz.2⟩)

end Langlands.Endoscopy.SplitBC
