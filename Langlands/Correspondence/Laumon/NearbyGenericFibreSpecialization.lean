import Langlands.Correspondence.Laumon.NearbyGenericFibreIso
import Langlands.Correspondence.Laumon.NearbyCyclesGenericRestriction

/-!
# The generic-fibre comparison and specialization

The module proves the fourth part of `NearbyGenericFibreComparisonStatement`
(`chartSpecialization_comp_nearbyGenericFibreComparison`): `chartSpecialization Λ f K` followed
by the generic-fibre comparison is `algebraicChartSpecialization Λ f K`. It is the case
`N = M_s`, `g = algebraicGenericFibreMap ι f`, `M = M_a`, `φ = algebraicGenericFibreHom ι f`,
`p = 𝟙` of `twistSpecializationMap_comp_pullbackExchange_of_total_eq_id_of_comp`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

/-- The generic-fibre comparison carries the specialization map of `M_s` to that of
`M_a`. -/
theorem chartSpecialization_comp_nearbyGenericFibreComparison
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    chartSpecialization Λ f K ≫ nearbyGenericFibreComparison Λ ι f K =
      algebraicChartSpecialization Λ f K :=
  eq_of_heq (twistSpecializationMap_comp_pullbackExchange_of_total_eq_id_of_comp Λ
    (traitNearbyModel ι f) (algebraicGenericFibreMap ι f) rfl
    (algebraicGenericFibreMap_fst_assoc ι f _) (algebraicTraitNearbyModel ι f)
    (algebraicTraitNearbyModel_eq ι f) (algebraicGenericFibreHom ι f) HEq.rfl HEq.rfl
    (p := 𝟙 (strictChart ι f)) (p' := 𝟙 (strictChart ι f)) HEq.rfl
    (Category.comp_id _) (Category.comp_id _) K HEq.rfl
    ((leftDerivedUpperStarId Λ (strictChart ι f)).app K)
    ((leftDerivedUpperStarId Λ (strictChart ι f)).app K) HEq.rfl)

end Langlands.Henniart.Laumon
