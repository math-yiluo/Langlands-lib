import Langlands.Correspondence.Laumon.VanishingCyclesGenericFibreTriangle

/-!
# Conjugating maps of vanishing-cycles triangles

The comparison of geometric generic fibres transports the corresponding morphism of triangles.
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

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- Third clause of `IsGenericCompatible`: the conjugate of `Φ(g)` by generic-fibre comparisons
that come from morphisms of triangles. -/
theorem exists_algebraicChartVanishingTriangle_map (S : VanishingCyclesMaps ι f)
    (hF : S.IsFunctorial)
    {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
        (condensedRingObj Λ (strictChart ι f)))} (g : K ⟶ K')
    (θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K) [IsIso θ]
    (h₁ : θ.hom₁ = 𝟙 _) (h₂ : θ.hom₂ = nearbyGenericFibreComparison Λ ι f K)
    (h₃ : θ.hom₃ = S.generic Λ K)
    (θ' : chartVanishingTriangle Λ f K' ⟶ algebraicChartVanishingTriangle Λ f K')
    (h₁' : θ'.hom₁ = 𝟙 _) (h₂' : θ'.hom₂ = nearbyGenericFibreComparison Λ ι f K')
    (h₃' : θ'.hom₃ = S.generic Λ K') :
    ∃ θ : algebraicChartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K',
      θ.hom₁ = L(((algebraicTraitNearbyModel ι f).i)^*⟦Λ⟧).map g ∧
        θ.hom₂ = ((algebraicTraitNearbyModel ι f).nearbyCycles Λ).map g ∧
        S.map Λ g ≫ S.generic Λ K' = S.generic Λ K ≫ θ.hom₃ := by
  exact exists_chosenCoconeTriangle_hom_conj
    (s := chartSpecialization Λ f K) (s' := chartSpecialization Λ f K')
    (t := algebraicChartSpecialization Λ f K) (t' := algebraicChartSpecialization Λ f K')
    θ (show IsIso θ from inferInstance) h₁ h₂ h₃ θ' h₁' h₂' h₃' (hF.1 Λ g)
    (nearbyGenericFibreComparison_naturality Λ ι f g)

/-- Third clause of `IsGenericCompatible` for generic-fibre comparisons that come from morphisms
of triangles. -/
theorem isGenericCompatible_map (hNG : NearbyGenericFibreComparisonStatement.{u})
    (S : VanishingCyclesMaps ι f) (hF : S.IsFunctorial)
    (hθ : ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
      [IsCommMonObj Λ] (K : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
      ∃ θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K,
        θ.hom₁ = 𝟙 _ ∧ θ.hom₂ = nearbyGenericFibreComparison Λ ι f K ∧
          θ.hom₃ = S.generic Λ K) :
    ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
    [IsCommMonObj Λ] {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))} (g : K ⟶ K'),
    ∃ θ : algebraicChartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K',
      θ.hom₁ = L(((algebraicTraitNearbyModel ι f).i)^*⟦Λ⟧).map g ∧
        θ.hom₂ = ((algebraicTraitNearbyModel ι f).nearbyCycles Λ).map g ∧
        S.map Λ g ≫ S.generic Λ K' = S.generic Λ K ≫ θ.hom₃ := by
  intro Λ _ _ K K' g
  obtain ⟨θ, h₁, h₂, h₃⟩ := hθ Λ K
  obtain ⟨θ', h₁', h₂', h₃'⟩ := hθ Λ K'
  have := isIso_chartVanishingTriangle_hom_algebraic Λ θ h₁ h₂ (((hNG k).2 Λ A ι X f).1 K)
  exact exists_algebraicChartVanishingTriangle_map Λ S hF g θ h₁ h₂ h₃ θ' h₁' h₂' h₃'

end VanishingCyclesMaps

end Langlands.Henniart.Laumon
