import Langlands.GroupScheme.HenselianComponents

/-! # Constant sections and components of the closed fibre -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.HenselianComponents

namespace Langlands.Ngo.Local

universe u

/-- Extend a point of the constant group to the parameter space, apply the
given homomorphism there, and restrict to the chosen arc. -/
def constantSection {K R : Type u} [Field K] [CommRing R]
    {C : Scheme.{u}} (p : C ⟶ Spec (CommRingCat.of K)) (a : Spec (CommRingCat.of R) ⟶ C)
    {Z : GroupScheme (Spec (CommRingCat.of K))} {J : GroupScheme C}
    (z : (baseChange p).obj Z ⟶ J) :
    rationalPoints Z →* rationalPoints ((baseChange a).obj J) :=
  (rationalPoints.map ((baseChange a).map z)).comp
    ((baseChangeSectionHom a _).comp (baseChangeSectionHom p Z))

/-- Surjectivity on geometric components at the closed parameter implies that
the images of constant sections meet every reduction component on the arc. -/
def CentralReductionStatement : Prop :=
  ∀ {K R : Type u} [Field K] [IsAlgClosed K] [CommRing R] [Algebra R K]
    {C : Scheme.{u}} (p : C ⟶ Spec (CommRingCat.of K)) (a : Spec (CommRingCat.of R) ⟶ C)
    (b : Spec (CommRingCat.of K) ⟶ C), Spec.algebraMap R K ≫ a = b → b ≫ p = 𝟙 _ →
    ∀ {Z : GroupScheme (Spec (CommRingCat.of K))} [LocallyOfFiniteType Z.X.hom]
      {J : GroupScheme C} [Smooth ((baseChange a).obj J).X.hom]
      [IsAffineHom ((baseChange a).obj J).X.hom] (z : (baseChange p).obj Z ⟶ J),
      Function.Surjective ((baseChange b).map z).hom.hom.left.continuous.connectedComponentsMap →
      Function.Surjective ((reductionComponent K ((baseChange a).obj J)).comp
        (constantSection p a z))

end Langlands.Ngo.Local
