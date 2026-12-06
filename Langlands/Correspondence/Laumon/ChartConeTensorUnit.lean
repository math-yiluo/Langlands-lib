import Langlands.Correspondence.Laumon.ChartConeTensor
import Langlands.CategoryTheory.DerivedUnitConeTensorUnit

/-!
# The unit law of the twists of the cone triangles of specialization on a strict chart

The tensor comparison `chartConeTensorHom : T(K) ⊗ Li^* W ⟶ T(K ⊗ W)` of the cone triangles of
specialization on a strict chart (module `Langlands.Correspondence.Laumon.ChartConeTensor`)
satisfies the unit law: its third component at `(K, 𝟙)`, followed by the map of cone triangles of
the right unitor of `K`, is `T(K)₃ ◁ ε⁻¹` followed by the right unitor, where `ε : 𝟙 ≅ Li^* 𝟙` is
the unit comparison of the strong monoidal derived pullback `Li^*`
(`chartConeTensorHom_unit_hom₃`).

It is `DerivedTensorCone.unitConeTensorHom_unit_hom₃_of_eq`; the hypothesis on `ε⁻¹` holds
because `(CondensedRing.leftDerivedUpperStarUnitIso Λ i).hom` of weil-conjectures is
`ε⁻¹ : Li^* 𝟙 ⟶ 𝟙`, defined as the derived counit of `Li^*` at the unit complex followed by the
image, through the homotopy quotient and localization, of the inverse unit comparison of the
pullback on complexes.

## Instances

As in `Langlands.Correspondence.Laumon.ChartConeTensor`, the monoidal structure of the derived
pullback for `derivedTensorMonoidal` (`derivedTensorMonoidalUpperStar`) is a local instance, and
the instance `ModuleRingedComparison.internalPullMonoidal` is removed.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.DerivedCone Langlands.DerivedTensorCone

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.internalPullMonoidal

attribute [local instance 50000] derivedTensorMonoidalUpperStar

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- **The unit law of `chartConeTensorHom`.** The third component of `chartConeTensorHom` at
`(K, 𝟙)` followed by the map of cone triangles of the right unitor of `K` is the third vertex of
`T(K)` whiskered with the inverse of the unit comparison of `Li^*`, followed by the right
unitor. -/
theorem chartConeTensorHom_unit_hom₃
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (traitNearbyModel ι f).total) Ab.{u + 1})
      (condensedRingObj Λ (traitNearbyModel ι f).total))) :
    (((chartConeTensorHom Λ f).app K).app (𝟙_ _)).hom₃ ≫
        ((derivedConeTriangle (whiskeredUnit (((traitNearbyModel ι f).i)^*⟦Λ⟧)
          (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j))).map (ρ_ K).hom).hom₃ =
      (((derivedConeTriangle (whiskeredUnit (((traitNearbyModel ι f).i)^*⟦Λ⟧)
          (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j))).obj K).obj₃ ◁
          (Functor.Monoidal.εIso L(((traitNearbyModel ι f).i)^*⟦Λ⟧)).inv) ≫
        (ρ_ _).hom := by
  refine unitConeTensorHom_unit_hom₃_of_eq _ _ _ ?_ K
  rw [Functor.Monoidal.inv_ε, Functor.mapCochainComplex_η]
  change (leftDerivedUpperStarUnitIso Λ _).hom = _
  have hh : ((((traitNearbyModel ι f).i)^*⟦Λ⟧.mapHomotopyCategoryFactors
      (ComplexShape.up ℤ)).app (𝟙_ _)).hom = 𝟙 _ := by
    simp [Functor.mapHomotopyCategoryFactors]
    rfl
  simp only [CondensedRing.leftDerivedUpperStarUnitIso, Functor.mapCochainComplexεIso,
    Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Functor.map_comp]
  exact trans_mapIso_trans_hom_of_hom_eq_id DerivedCategory.Qh
    (HomotopyCategory.quotient _ (ComplexShape.up ℤ)) _ _ hh _ _

end Langlands.Henniart.Laumon
