import Langlands.Correspondence.Laumon.VanishingCyclesGenericFibreTriangle

/-!
# Conjugating the arithmetic action on vanishing-cycles triangles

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

/-- Fourth clause of `IsGenericCompatible`: the conjugate of `φ_σ` by the generic-fibre
comparison. -/
theorem exists_algebraicChartVanishingTriangle_act (S : VanishingCyclesMaps ι f)
    (hE : S.IsEquivariant)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (τ : algebraicGenericClosure k →+* algebraicGenericClosure k)
    (hτ : τ.comp (algebraMap (endGenericClosure k) (algebraicGenericClosure k)) =
      (algebraMap (endGenericClosure k) (algebraicGenericClosure k)).comp σ.toRingHom)
    (hG : L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map
        (nearbyGenericFibreComparison Λ ι f (strictChartPullback Λ ι f B)) ≫
          algebraicNearbyCyclesAction Λ f B σ hσ τ hτ =
        nearbyCyclesAction Λ f B σ hσ ≫
          nearbyGenericFibreComparison Λ ι f (strictChartPullback Λ ι f B))
    (θ : chartVanishingTriangle Λ f (strictChartPullback Λ ι f B) ⟶
      algebraicChartVanishingTriangle Λ f (strictChartPullback Λ ι f B)) [IsIso θ]
    (h₁ : θ.hom₁ = 𝟙 _)
    (h₂ : θ.hom₂ = nearbyGenericFibreComparison Λ ι f (strictChartPullback Λ ι f B))
    (h₃ : θ.hom₃ = S.generic Λ (strictChartPullback Λ ι f B)) :
    ∃ θ : (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)).mapTriangle.obj
          (algebraicChartVanishingTriangle Λ f (strictChartPullback Λ ι f B)) ⟶
        algebraicChartVanishingTriangle Λ f (strictChartPullback Λ ι f B),
      θ.hom₁ = specialFibreAction Λ f B σ hσ ∧
        θ.hom₂ = algebraicNearbyCyclesAction Λ f B σ hσ τ hτ ∧
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map
            (S.generic Λ (strictChartPullback Λ ι f B)) ≫ θ.hom₃ =
          S.act Λ B σ hσ ≫ S.generic Λ (strictChartPullback Λ ι f B) := by
  exact exists_chosenCoconeTriangle_hom_mapTriangle_conj L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)
    (s := chartSpecialization Λ f (strictChartPullback Λ ι f B))
    (s' := chartSpecialization Λ f (strictChartPullback Λ ι f B))
    (t := algebraicChartSpecialization Λ f (strictChartPullback Λ ι f B))
    (t' := algebraicChartSpecialization Λ f (strictChartPullback Λ ι f B))
    θ (show IsIso θ from inferInstance) h₁ h₂ h₃ θ h₁ h₂ h₃ ((hE.1 Λ B).1 σ hσ) rfl hG

/-- Fourth clause of `IsGenericCompatible` for generic-fibre comparisons that come from morphisms
of triangles. -/
theorem isGenericCompatible_act (hNG : NearbyGenericFibreComparisonStatement.{u})
    (S : VanishingCyclesMaps ι f) (hE : S.IsEquivariant)
    (hθ : ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
      [IsCommMonObj Λ] (K : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
      ∃ θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K,
        θ.hom₁ = 𝟙 _ ∧ θ.hom₂ = nearbyGenericFibreComparison Λ ι f K ∧
          θ.hom₃ = S.generic Λ K) :
    ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
    [IsCommMonObj Λ] (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)))
          (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι)
    (τ : algebraicGenericClosure k →+* algebraicGenericClosure k)
    (hτ : τ.comp (algebraMap (endGenericClosure k) (algebraicGenericClosure k)) =
      (algebraMap (endGenericClosure k) (algebraicGenericClosure k)).comp σ.toRingHom),
    ∃ θ : (L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧)).mapTriangle.obj
          (algebraicChartVanishingTriangle Λ f (strictChartPullback Λ ι f B)) ⟶
        algebraicChartVanishingTriangle Λ f (strictChartPullback Λ ι f B),
      θ.hom₁ = specialFibreAction Λ f B σ hσ ∧
        θ.hom₂ = algebraicNearbyCyclesAction Λ f B σ hσ τ hτ ∧
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map
            (S.generic Λ (strictChartPullback Λ ι f B)) ≫ θ.hom₃ =
          S.act Λ B σ hσ ≫ S.generic Λ (strictChartPullback Λ ι f B) := by
  intro Λ _ _ B σ hσ τ hτ
  obtain ⟨θ, h₁, h₂, h₃⟩ := hθ Λ (strictChartPullback Λ ι f B)
  have := isIso_chartVanishingTriangle_hom_algebraic Λ θ h₁ h₂
    (((hNG k).2 Λ A ι X f).1 (strictChartPullback Λ ι f B))
  exact exists_algebraicChartVanishingTriangle_act Λ S hE B σ hσ τ hτ
    (((hNG k).2 Λ A ι X f).2.1 B σ hσ τ hτ) θ h₁ h₂ h₃

end VanishingCyclesMaps

end Langlands.Henniart.Laumon
