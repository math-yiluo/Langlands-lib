import Langlands.Endoscopy.EllipticSL2.Scheme
import Langlands.GroupScheme.PointCentralizer
import Langlands.GroupScheme.Products
import Langlands.GroupScheme.Torus.MaximalAmbient

/-! # The centralizer of a quadratic norm-one element times the identity -/

noncomputable section

universe u

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme Endoscopy.EllipticSL2
open CategoryTheory.MonoidalCategory
open scoped MatrixGroups CategoryTheory.MonObj

set_option autoImplicit false

/-- The product element is noncentral in the ambient group, central in the matching
product, and has a nontoral centralizer represented by the indicated product embedding. -/
def SL2ProductStatement : Prop :=
  (∀ (R : Type u) [CommRing R] (d : R) (z : Torus d), IsUnit z.val.val.im →
    ∀ g : SL(2, R) × SL(2, R), Commute g (embed d z, 1) ↔
      ∃! w : Torus d × SL(2, R), (embed d w.1, w.2) = g) ∧
  ∀ (F : Type u) [Field F] [CharZero F] (d : F) [Fact (¬ IsSquare d)]
    (z : Torus d), z.val.val.im ≠ 0 →
    let S := SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)
    let T := (schemeTorus d).toGrp
    let x := (productPointsEquiv S S (𝟙_ _)).symm (rationalSection d z, 1)
    (embed d z, (1 : SL(2, F))) ∉ Subgroup.center (SL(2, F) × SL(2, F)) ∧
    (z, (1 : SL(2, F))) ∈ Subgroup.center (Torus d × SL(2, F)) ∧
    ((S ⊗ S).pointCentralizer x).IsRepresentedBy (schemeEmbed d ⊗ₘ 𝟙 S) ∧
    ¬ IsTorus (T ⊗ S)

end Langlands.Stabilization.Singular
