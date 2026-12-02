import Langlands.Correspondence.Laumon.VanishingCyclesTriangleReductionStatement
import Langlands.Correspondence.Laumon.VanishingCyclesSequence
import Langlands.Correspondence.Laumon.VanishingCyclesGenericFibreMaps
import Langlands.Correspondence.Laumon.VanishingCyclesGenericFibreAction
import Langlands.Correspondence.Laumon.VanishingCyclesGenericFibreCoefficients

/-!
# The vanishing-cycles system from its part over `Ω_s`

`vanishingCyclesTriangleReduction` proves `VanishingCyclesTriangleReductionStatement` by
choosing morphisms between the two vanishing-cycles triangles and assembling their
functoriality, arithmetic and coefficient compatibilities.
-/

noncomputable section

universe u


open CategoryTheory Limits AlgebraicGeometry Pretriangulated

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

variable {k : Type u} [Field k]

variable {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  {f : X ⟶ Spec (.of A)}

namespace VanishingCyclesMaps

/-- A system of maps whose generic-fibre comparisons are the third components of morphisms of
triangles over the identity and the generic-fibre comparison of nearby cycles is compatible with
the generic fibre, once its other maps are compatible and `NearbyGenericFibreComparisonStatement`
holds. -/
theorem isGenericCompatible_of (hNG : NearbyGenericFibreComparisonStatement.{u})
    (S : VanishingCyclesMaps ι f) (hF : S.IsFunctorial) (hE : S.IsEquivariant)
    (hC : S.IsCoefficientCompatible)
    (hθ : ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
      [IsCommMonObj Λ] (K : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
      ∃ θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K,
        θ.hom₁ = 𝟙 _ ∧ θ.hom₂ = nearbyGenericFibreComparison Λ ι f K ∧
          θ.hom₃ = S.generic Λ K) :
    S.IsGenericCompatible :=
  ⟨hθ, isGenericCompatible_isIso hNG S hθ, isGenericCompatible_map hNG S hF hθ,
    isGenericCompatible_act hNG S hE hθ, isGenericCompatible_coeff hNG S hC hθ⟩

end VanishingCyclesMaps

/-- **The vanishing-cycles triangle and its system of maps from the part over `Ω_s`**:
`VanishingCyclesMapsStatement` and `NearbyGenericFibreComparisonStatement` imply
`VanishingCyclesTriangleStatement`. -/
theorem vanishingCyclesTriangleReduction : VanishingCyclesTriangleReductionStatement.{u} := by
  intro hM hNG k _ A _ ι X f
  refine ⟨fun Λ _ _ K => chartVanishingTriangle_distinguished_exact Λ f K, ?_⟩
  obtain ⟨S, hF, hE, hC⟩ := hM k A ι X f
  have hθ : ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
      [IsCommMonObj Λ] (K : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
      ∃ θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K,
        θ.hom₁ = 𝟙 _ ∧ θ.hom₂ = nearbyGenericFibreComparison Λ ι f K :=
    fun Λ _ _ K => exists_chartVanishingTriangle_hom_algebraic Λ K
      (((hNG k).2 Λ A ι X f).2.2.1 K)
  let S' : VanishingCyclesMaps ι f :=
    { map := S.map
      act := S.act
      coeff := S.coeff
      generic := fun Λ _ _ K => (Classical.choose (hθ Λ K)).hom₃ }
  have hF' : S'.IsFunctorial := hF
  have hE' : S'.IsEquivariant := hE
  have hC' : S'.IsCoefficientCompatible := hC
  exact ⟨S', hF', hE', hC', VanishingCyclesMaps.isGenericCompatible_of hNG S' hF' hE' hC'
    (fun Λ _ _ K => ⟨Classical.choose (hθ Λ K), (Classical.choose_spec (hθ Λ K)).1,
      (Classical.choose_spec (hθ Λ K)).2, rfl⟩)⟩

end Langlands.Henniart.Laumon
