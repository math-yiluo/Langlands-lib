import Langlands.CategoryTheory.LeftDerivedSingleHom
import WeilConjectures.SixFunctors.NearbyCycles.HomComp
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Sections

/-!
# Derived pullback of global sections of degree-zero complexes

For a morphism of schemes `p : S ⟶ T` and a commutative condensed coefficient ring `Λ`, the
derived pullback `Lp^*` of pro-étale module objects is computed on a complex `M[0]` concentrated
in degree zero by the ordinary pullback: `Lp^*(M[0]) ⟶ (p^* M)[0]` is the counit of the left
derived functor followed by the identity in degree zero (`leftDerivedSingleHom`).

This module shows that pulling back a global section along `p` commutes with this comparison.
`εIso_hom_comp_leftDerivedSingleHom` treats the unit `𝟙 ≅ Lp^* 𝟙` of the monoidal functor
`Lp^*`: it becomes the unit `𝟙 ≅ p^* 𝟙` of `p^*` in degree zero.
`leftDerivedUpperStarCompOfEq_inv_app_single` treats composites: a global section
`u : 𝟙 ⟶ Lq^*(M[0])` coming from `w : 𝟙 ⟶ q^* M`, pulled back along `p` and carried to
`L(pq)^*(M[0])` by the composition isomorphism, comes from the pulled-back section
`upperStarSectionMap Λ p h M w` of `(pq)^* M`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory DerivedCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

-- The instance choices of the derived categories of pro-étale module objects used in the
-- Library's statements about them.
attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

-- The pullback of module objects is used with the monoidal structure of the package's pullback
-- of condensed coefficient modules, from which the monoidal structure of the derived pullback
-- and its unit comparison `leftDerivedUpperStarUnitIso` are built.
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.internalPullMonoidal

namespace Langlands.AlgebraicGeometry

open Langlands.CategoryTheory

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {S T B : Scheme.{u}}

/-- The unit comparison `𝟙 ≅ Lp^* 𝟙` of the derived pullback, followed by the morphism
`Lp^*(𝟙[0]) ⟶ N[0]` induced by `φ : p^* 𝟙 ⟶ N`, is the morphism of degree-zero complexes induced
by `ε ≫ φ`, where `ε : 𝟙 ≅ p^* 𝟙` is the unit comparison of the pullback of module objects. -/
theorem εIso_hom_comp_leftDerivedSingleHom (p : S ⟶ T)
    {N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology S) Ab.{u + 1}) (condensedRingObj Λ S)}
    (φ : (p)^*⟦Λ⟧.obj 𝟙ₘ ⟶ N) :
    (Functor.Monoidal.εIso L((p)^*⟦Λ⟧)).hom ≫ leftDerivedSingleHom (p)^*⟦Λ⟧ φ =
      (singleFunctor _ 0).map ((Functor.Monoidal.εIso (p)^*⟦Λ⟧).hom ≫ φ) := by
  have h₁ : leftDerivedSingleHom (p)^*⟦Λ⟧ φ =
      leftDerivedSingleHom (p)^*⟦Λ⟧ (Functor.Monoidal.εIso (p)^*⟦Λ⟧).inv ≫
        (singleFunctor _ 0).map ((Functor.Monoidal.εIso (p)^*⟦Λ⟧).hom ≫ φ) := by
    refine ((leftDerivedSingleHom_comp (p)^*⟦Λ⟧ _ _).trans ?_).symm
    rw [Iso.inv_hom_id_assoc]
  have h₂ : (Functor.Monoidal.εIso L((p)^*⟦Λ⟧)).hom ≫
      leftDerivedSingleHom (p)^*⟦Λ⟧ (Functor.Monoidal.εIso (p)^*⟦Λ⟧).inv = 𝟙 _ := by
    have e : leftDerivedSingleHom (p)^*⟦Λ⟧ (Functor.Monoidal.εIso (p)^*⟦Λ⟧).inv =
        (leftDerivedUpperStarUnitIso Λ p).hom :=
      (CondensedRing.leftDerivedUpperStarUnitIso_hom_eq Λ p).symm
    rw [e]
    exact (leftDerivedUpperStarUnitIso Λ p).inv_hom_id
  rw [h₁]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun x => x ≫ (singleFunctor _ 0).map ((Functor.Monoidal.εIso (p)^*⟦Λ⟧).hom ≫ φ))
      h₂).trans (Category.id_comp _))

/-- **The derived descent datum on sections in degree zero.** Let `p ≫ q = pq`, let `M` be a
module object on `B`, and let `u : 𝟙 ⟶ Lq^*(M[0])` be a global section of the derived pullback
which, followed by `Lq^*(M[0]) ≅ (q^* M)[0]`, is induced by `w : 𝟙 ⟶ q^* M`. Then pulling `u`
back along `p` (the unit comparison `𝟙 ≅ Lp^* 𝟙`, then `Lp^* u`, then the composition isomorphism
`Lp^* Lq^* ≅ L(pq)^*`), followed by `L(pq)^*(M[0]) ≅ ((pq)^* M)[0]`, is induced by the pulled-back
section `upperStarSectionMap Λ p h M w` of `(pq)^* M`. -/
theorem leftDerivedUpperStarCompOfEq_inv_app_single (p : S ⟶ T) {q : T ⟶ B} {pq : S ⟶ B}
    (h : p ≫ q = pq)
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology B) Ab.{u + 1}) (condensedRingObj Λ B))
    (w : 𝟙ₘ ⟶ (q)^*⟦Λ⟧.obj M)
    (u : 𝟙_ (DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1})
        (condensedRingObj Λ T))) ⟶ L((q)^*⟦Λ⟧).obj ((singleFunctor _ 0).obj M))
    (hu : u ≫ leftDerivedSingleHom (q)^*⟦Λ⟧ (𝟙 _) = (singleFunctor _ 0).map w) :
    (Functor.Monoidal.εIso L((p)^*⟦Λ⟧)).hom ≫ L((p)^*⟦Λ⟧).map u ≫
        (leftDerivedUpperStarCompOfEq Λ h).inv.app _ ≫ leftDerivedSingleHom (pq)^*⟦Λ⟧ (𝟙 _) =
      (singleFunctor _ 0).map (upperStarSectionMap Λ p h M w) := by
  subst h
  have key := leftDerivedFunctorFactorIso_inv_app_single (upperStarComp Λ p q) w u hu
  have hc : leftDerivedUpperStarCompOfEq Λ (rfl : p ≫ q = p ≫ q) =
      Functor.leftDerivedFunctorFactorIso (upperStarComp Λ p q) := rfl
  have hs : upperStarSectionMap Λ p (rfl : p ≫ q = p ≫ q) M w =
      (Functor.Monoidal.εIso (p)^*⟦Λ⟧).hom ≫ (p)^*⟦Λ⟧.map w ≫ (upperStarComp Λ p q).inv.app M := by
    rw [upperStarSectionMap, eqToHom_refl, Category.comp_id]
  rw [hc, hs]
  exact (congrArg (fun x => (Functor.Monoidal.εIso L((p)^*⟦Λ⟧)).hom ≫ x) key).trans
    (εIso_hom_comp_leftDerivedSingleHom Λ p _)

end Langlands.AlgebraicGeometry
