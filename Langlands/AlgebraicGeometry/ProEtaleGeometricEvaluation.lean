import Langlands.AlgebraicGeometry.ProEtaleGeometricGermComparison
import WeilConjectures.AlgebraicGeometry.ProEtaleInverseImage
import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.Defs

/-! # Geometric pro-étale stalks and evaluation of inverse image sheaves -/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.ProEtale

namespace Langlands.AlgebraicGeometry

/-- The section of the base-changed neighbourhood determined by a lift. -/
def geometricProEtaleSection {X : Scheme.{u}} {K : Type u} [Field K]
    (t : Spec (.of K) ⟶ X) (U : X.ProEt)
    (x : Over.mk t ⟶ (ProEt.forget X).obj U) :
    ProEt.mk (𝟙 (Spec (.of K))) ⟶ (proEtaleBaseChange t).obj U :=
  MorphismProperty.Over.homMk
    (pullback.lift x.left (𝟙 _) (show x.left ≫ U.hom = 𝟙 _ ≫ t from
      (Over.w x).trans (Category.id_comp t).symm))
    (pullback.lift_snd _ _ _)

/-- On sheaves with values in a Grothendieck abelian category, the geometric
stalk agrees with evaluation of the inverse image at the terminal object.
The comparison sends germs to restrictions along the corresponding sections. -/
def ProEtaleGeometricEvaluationStatement : Prop :=
  ∀ (A : Type v) [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
    (X : Scheme.{u}) (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ X),
    ∃ e : (geometricProEtalePoint t).sheafFiber (A := A) ≅
        upperStar A t ⋙ sheafToPresheaf (ProEt.topology (Spec (.of K))) A ⋙
          (evaluation _ A).obj (op (ProEt.mk (𝟙 (Spec (.of K))))),
      ∀ (P : Sheaf (ProEt.topology X) A) (U : X.ProEt)
        (x : Over.mk t ⟶ (ProEt.forget X).obj U),
        (geometricProEtalePoint t).toPresheafFiber U ⟨x⟩ P.obj ≫ e.hom.app P =
          ((upperStarLowerStarAdjunction A t).unit.app P).hom.app (op U) ≫
            ((upperStar A t).obj P).obj.map (geometricProEtaleSection t U x).op

end Langlands.AlgebraicGeometry
