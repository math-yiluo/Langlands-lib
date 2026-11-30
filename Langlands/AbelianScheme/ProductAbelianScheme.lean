import Langlands.AbelianScheme.Basic

/-! # The product of two abelian schemes -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

variable {S : Scheme.{u}} (A B : AbelianScheme S)

/-- The fibre product of two abelian schemes over the base, with the product
group law: the cartesian monoidal product of the two group objects over the
base. -/
def prod : AbelianScheme S where
  toGrp := A.toGrp ⊗ B.toGrp
  comm := by
    change IsCommMonObj (A.X ⊗ B.X)
    infer_instance
  smooth := by
    change Smooth (Limits.pullback.fst A.X.hom B.X.hom ≫ A.X.hom)
    infer_instance
  proper := by
    change IsProper (Limits.pullback.fst A.X.hom B.X.hom ≫ A.X.hom)
    infer_instance
  geometricallyConnected := by
    change GeometricallyConnected (Limits.pullback.fst A.X.hom B.X.hom ≫ A.X.hom)
    exact GeometricallyConnected.comp _ _

lemma prod_X_left : (prod A B).X.left = Limits.pullback A.X.hom B.X.hom := rfl

lemma prod_X_hom : (prod A B).X.hom = Limits.pullback.fst A.X.hom B.X.hom ≫ A.X.hom := rfl

instance smooth_tensor_hom : Smooth (A.X ⊗ B.X).hom := (prod A B).smooth

/-- The fibre product of two abelian schemes as a pullback square of their
structure morphisms. -/
lemma abelianProductIsPullback : IsPullback (Limits.pullback.fst A.X.hom B.X.hom)
    (Limits.pullback.snd A.X.hom B.X.hom) A.X.hom B.X.hom :=
  IsPullback.of_hasPullback _ _

instance isProper_tensor_hom : IsProper (A.X ⊗ B.X).hom := (prod A B).proper

end Langlands.AbelianScheme
