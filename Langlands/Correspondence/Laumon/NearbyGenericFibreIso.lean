import Langlands.Correspondence.Laumon.NearbyGenericFibreLift

/-!
# Invertibility of the generic-fibre comparison

The model `M_a = algebraicTraitNearbyModel ι f` has the total space, special fibre and `i` of
`M_s = traitNearbyModel ι f`, generic fibre `algebraicNearbyGeneric ι f` and `j_a = g ≫ j_s` for
the map `g = algebraicGenericFibreMap ι f` of geometric generic fibres
(`algebraicTraitNearbyModel_eq`). Since `g` is a universal homeomorphism, the weil-conjectures
theorem `NearbyCyclesModel.Hom.isIso_pullbackExchange_app_of_isUniversalHomeomorphism_of_eq`
makes the pullback exchange of `algebraicGenericFibreHom ι f` invertible at every complex
(`isIso_algebraicGenericFibreHom_pullbackExchange_app`). Hence the generic-fibre comparison
`nearbyGenericFibreComparison Λ ι f K` is invertible (`isIso_nearbyGenericFibreComparison`): the
second part of `NearbyGenericFibreComparisonStatement`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- `M_a` is the model with the total space, special fibre and `i` of `M_s`, generic fibre
`algebraicNearbyGeneric ι f` and `j = g ≫ j_s`. -/
theorem algebraicTraitNearbyModel_eq :
    algebraicTraitNearbyModel ι f =
      ⟨(traitNearbyModel ι f).total, algebraicNearbyGeneric ι f,
        algebraicGenericFibreMap ι f ≫ (traitNearbyModel ι f).j, (traitNearbyModel ι f).i,
        (algebraicTraitNearbyModel ι f).ε⟩ := by
  have hj : (algebraicTraitNearbyModel ι f).j =
      algebraicGenericFibreMap ι f ≫ (traitNearbyModel ι f).j :=
    (algebraicGenericFibreMap_fst_assoc ι f _).symm
  change (⟨_, _, (algebraicTraitNearbyModel ι f).j, _, _⟩ : NearbyCyclesModel _ _) = _
  rw [hj]
  rfl

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The pullback exchange of `algebraicGenericFibreHom ι f` is invertible at every complex. -/
theorem isIso_algebraicGenericFibreHom_pullbackExchange_app
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    IsIso (((algebraicGenericFibreHom ι f).pullbackExchange Λ).app K) :=
  haveI : IsUniversalHomeomorphism (X := algebraicNearbyGeneric ι f)
      (Y := (traitNearbyModel ι f).generic) (algebraicGenericFibreMap ι f) :=
    isUniversalHomeomorphism_algebraicGenericFibreMap ι f
  NearbyCyclesModel.Hom.isIso_pullbackExchange_app_of_isUniversalHomeomorphism_of_eq Λ
    (traitNearbyModel ι f) (algebraicGenericFibreMap ι f) (algebraicTraitNearbyModel ι f)
    (algebraicTraitNearbyModel_eq ι f) (algebraicGenericFibreHom ι f) HEq.rfl HEq.rfl K

/-- The generic-fibre comparison is invertible. -/
theorem isIso_nearbyGenericFibreComparison
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    IsIso (nearbyGenericFibreComparison Λ ι f K) := by
  unfold nearbyGenericFibreComparison
  exact IsIso.comp_isIso' ((leftDerivedUpperStarId Λ (strictChartSpecial ι f)).app _).isIso_inv
    (IsIso.comp_isIso' (isIso_algebraicGenericFibreHom_pullbackExchange_app ι f Λ K)
      (((algebraicTraitNearbyModel ι f).nearbyCycles Λ).mapIso
        ((leftDerivedUpperStarId Λ (strictChart ι f)).app K)).isIso_hom)

end Langlands.Henniart.Laumon
