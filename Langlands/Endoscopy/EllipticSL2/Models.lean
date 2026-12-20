import Langlands.Endoscopy.EllipticSL2.Matrix
import Langlands.Endoscopy.SimultaneousTransfer.Source
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.SpecialLinear
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # The neutral and full centralizers in an elliptic trace fibre -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj MatrixGroups

namespace Langlands.Endoscopy.EllipticSL2

open GroupScheme SimultaneousTransfer

universe u

/-- The group scheme whose rational points give the group of determinant-one matrices. -/
abbrev group (F : Type u) [Field F] :=
  SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)

/-- Matrix coordinates on the rational points of the group scheme. -/
def rationalMatrix (F : Type u) [Field F] : rationalPoints (group F) ≃* SL(2, F) :=
  (GaloisPointComparison.rationalCoeffEquiv F (group F)).trans
    (SpecialLinear.affinePointsEquiv (Fin 2) (CommRingCat.of F) (CommAlgCat.of F F))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- For every rational representative of the elliptic trace fibre, the neutral
centralizer already gives the whole centralizer used in the orbital integral. -/
def ModelsStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (d : F) [Fact (¬ IsSquare d)]
    (z : Torus d), z.val.val.im ≠ 0 →
    ∀ δ : SL(2, F), δ.val.trace = (embed d z).val.trace →
      let e := rationalMatrix F
      let θ := Iso.refl (group F)
      let p := e.symm δ
      Nonempty (RegularModel θ p) ∧
      ∀ S : SemisimpleModel θ p, IsTorus S.Z ∧
        neutralPoints S.i = (rationalTwist θ).centralizer p ∧
        (neutralPoints S.i).map e.toMonoidHom = Subgroup.centralizer {δ} ∧
        (δ = embed d z → (neutralPoints S.i).map e.toMonoidHom = (embed d).range)

end Langlands.Endoscopy.EllipticSL2
