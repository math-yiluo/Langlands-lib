import Langlands.Endoscopy.GenericIntertwining.UnitaryLeviParameter

/-! # The conjugate pairing on the middle unitary parameter -/

namespace Langlands.Endoscopy.GenericIntertwining

open Parameter Weil.Local QuasiSplitUnitary
open _root_.Langlands.Endoscopy.Classification
open _root_.Langlands.LocalFactor.CommonClosure

universe u

/-- The pairing equations for the residual parameter in the common
closure, at any choice of outside lift. In particular the determinant
of the matrix at the square of the lift is one. -/
def UnitaryResidualParityStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (D : Extension F)
    (q : Quadratic (localWeilGroup F)), q.val.ker = weilSubgroup F D →
  ∀ (m : ℕ) (ψ : (unitaryIndex q m).Param)
    (φ₀ : LRep .nonarchimedean (weilSubgroup F D) m)
    (φ : LRep .nonarchimedean (unitaryIndex q m).Weil (unitaryIndex q m).degree),
    RepresentsTemperedParameter (unitaryIndex q m) ψ φ →
    (∀ (w : (unitaryIndex q m).Weil) (hw : CoTempered.ground _ w ∈ weilSubgroup F D) (x : SL₂),
      φ.val (w,x) = φ₀.val (⟨CoTempered.ground _ w,hw⟩,x)) →
  ∀ s : localWeilGroup F, s ∉ weilSubgroup F D →
    ∃ B : ComplexGL m,
      (∀ x y : weilSubgroup F D, y.val = s⁻¹ * x.val * s → ∀ d : SL₂,
        (φ₀.val (y,d)).val.transpose * B.val * (φ₀.val (x,d)).val = B.val) ∧
      ∀ h₂ : s ^ 2 ∈ weilSubgroup F D,
        B.val.transpose = ((-1 : ℂ) ^ (m - 1)) • (B.val * (φ₀.val (⟨s ^ 2,h₂⟩,1)).val) ∧
        (φ₀.val (⟨s ^ 2,h₂⟩,1)).val.det = 1

end Langlands.Endoscopy.GenericIntertwining
