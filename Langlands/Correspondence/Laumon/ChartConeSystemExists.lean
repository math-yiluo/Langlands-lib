import Langlands.Correspondence.Laumon.ChartConeActionLaws
import Langlands.Correspondence.Laumon.ChartConeCoefficientLaws
import Langlands.Correspondence.Laumon.VanishingCyclesTriangleReduction
import Langlands.Correspondence.Laumon.VanishingCyclesMapsReduction
import Langlands.Correspondence.Laumon.NearbyGenericFibreProof

/-!
# The system of maps transported from the cones of specialization over a strict ring

For a chart over an arbitrary ring `A` with a ring map `ι : A → endStrictRing k`, the maps of
vanishing cycles and the arithmetic action transported from the functorial cones of
specialization form a system of maps, once completed by the comparison with the algebraic generic
fibre.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})

/-- **The system of maps transported from the cones of specialization.** For a chart over a ring
`A` with a ring map `ι : A → endStrictRing k`, there is a system of maps on the chosen vanishing
cycles whose maps `Φ(v)` and whose arithmetic action are transported from the functorial cones of
specialization `chartSpecializationCone` and the third components of the action triangles. -/
theorem exists_isSystem_strictChartConeSystem :
    ∃ S : VanishingCyclesMaps ι f, S.IsSystem ∧
      (∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
        {K K' : DerivedCategory (CategoryTheory.Mod
          (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
            (condensedRingObj Λ (strictChart ι f)))} (v : K ⟶ K'),
        S.map Λ v = (chartSpecializationCone (ι := ι) Λ f h).transportMap
          (chartVanishingTriangle_distinguished (ι := ι) Λ f) v) ∧
      ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
        (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
          (condensedRingObj Λ X))) (σ : Gal(endGenericClosure k/endField k))
        (hσ : (strictRingGalois σ).comp ι = ι),
        S.act Λ B σ hσ =
          (chartSpecializationCone (ι := ι) Λ f h).transportHom
            (chartVanishingTriangle_distinguished (ι := ι) Λ f)
            (chartSpecializationCone (ι := ι) Λ f h)
            (chartVanishingTriangle_distinguished (ι := ι) Λ f)
            L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)
            (chartActTriangle Λ f h B σ hσ).hom₃ := by
  let C := chartConeSystem (ι := ι) f h (fun a _ K => chartConeCoefficient f h a K)
  have hθ : ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
      [IsCommMonObj Λ] (K : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
      ∃ θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K,
        θ.hom₁ = 𝟙 _ ∧ θ.hom₂ = nearbyGenericFibreComparison Λ ι f K :=
    fun Λ _ _ K => exists_chartVanishingTriangle_hom_algebraic Λ K
      (chartSpecialization_comp_nearbyGenericFibreComparison Λ f K)
  let S : VanishingCyclesMaps ι f :=
    { map := C.toMaps.map
      act := C.toMaps.act
      coeff := C.toMaps.coeff
      generic := fun Λ _ _ K => (Classical.choose (hθ Λ K)).hom₃ }
  have hF : S.IsFunctorial := C.toMaps_isFunctorial
  have hE : S.IsEquivariant := C.toMaps_isEquivariant (chartConeSystem_isEquivariant f h _)
  have hC : S.IsCoefficientCompatible :=
    C.toMaps_isCoefficientCompatible (chartConeSystem_isCoefficientCompatible f h)
  exact ⟨S, ⟨hF, hE, hC, VanishingCyclesMaps.isGenericCompatible_of
    nearbyGenericFibreComparison_spec S hF hE hC
    (fun Λ _ _ K => ⟨Classical.choose (hθ Λ K), (Classical.choose_spec (hθ Λ K)).1,
      (Classical.choose_spec (hθ Λ K)).2, rfl⟩)⟩, fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl⟩

end Langlands.Henniart.Laumon
