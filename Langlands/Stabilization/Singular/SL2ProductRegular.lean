import Langlands.Stabilization.Singular.RelativeRegular
import Langlands.Endoscopy.EllipticSL2.Scheme
import Langlands.GroupScheme.Torus.InducedProducts
import Langlands.GroupScheme.Torus.Maximal

/-! # The geometric match for the singular product example -/

universe u

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme Endoscopy.EllipticSL2
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

/-- On the product of two norm-one tori the match is relatively regular after every
field extension, with the indicated torus maximal on both sides. -/
def SL2ProductRegularStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (d : F) [Fact (¬ IsSquare d)]
    (z : Torus d), z.val.val.im ≠ 0 →
    let S := SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)
    let T := (schemeTorus d).toGrp
    let P := CommGroupScheme.prod (schemeTorus d) (schemeTorus d)
    let j : P.toGrp ⟶ T ⊗ S := 𝟙 T ⊗ₘ schemeEmbed d
    let i : P.toGrp ⟶ S ⊗ S := schemeEmbed d ⊗ₘ schemeEmbed d
    let x := (productPointsEquiv T T (𝟙_ _)).symm ((rationalTorusEquiv d).symm z, 1)
    (productPointsEquiv T S (𝟙_ _) (x ≫ j.hom.hom) = ((rationalTorusEquiv d).symm z, 1)) ∧
    (productPointsEquiv S S (𝟙_ _) (x ≫ i.hom.hom) = (rationalSection d z, 1)) ∧
    ∀ (K : Type u) [Field K] [Algebra F K],
      let b := Spec.map (CommRingCat.ofHom (algebraMap F K))
      let P' := (CommGroupScheme.baseChange b).obj P
      let f := GroupScheme.baseChange b
      let y := (baseChangeBasePointsEquiv b P.toGrp).symm (toUnit (Over.mk b) ≫ x)
      IsMaximalTorus (T := P') (f.map j) ∧ IsMaximalTorus (T := P') (f.map i) ∧
      ∃ (_ : IsAffineHom (f.obj (S ⊗ S)).X.hom) (_ : IsAffineHom (f.obj (T ⊗ S)).X.hom),
        IsRelativelyRegular (T := P') (f.map i) (f.map j) y

end Langlands.Stabilization.Singular
