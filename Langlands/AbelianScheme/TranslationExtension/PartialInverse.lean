import Mathlib.AlgebraicGeometry.Restrict

/-! # Morphisms on open subschemes that are inverse to each other -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme.TranslationExtension

variable {T : Scheme.{u}} {U₁ U₂ : T.Opens}

/-- Let `φ : U₁ ⟶ T` and `ψ : U₂ ⟶ T` be morphisms on open subschemes of `T` such that
`ψ ∘ φ` is the inclusion on `φ⁻¹(U₂)` and `φ ∘ ψ` is the inclusion on `ψ⁻¹(U₁)`. Then `φ`
restricted to `φ⁻¹(U₂)` is an open immersion with the same image as `ψ⁻¹(U₁)`. -/
theorem isOpenImmersion_of_restrict_inverse (φ : U₁.toScheme ⟶ T) (ψ : U₂.toScheme ⟶ T)
    (h₁ : φ ∣_ U₂ ≫ ψ = (φ ⁻¹ᵁ U₂).ι ≫ U₁.ι)
    (h₂ : ψ ∣_ U₁ ≫ φ = (ψ ⁻¹ᵁ U₁).ι ≫ U₂.ι) :
    IsOpenImmersion ((φ ⁻¹ᵁ U₂).ι ≫ φ) ∧
      Set.range ((φ ⁻¹ᵁ U₂).ι ≫ φ).base = Set.range ((ψ ⁻¹ᵁ U₁).ι ≫ U₂.ι).base := by
  have hα : Set.range (φ ∣_ U₂).base ⊆ Set.range (ψ ⁻¹ᵁ U₁).ι.base := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    change ψ ((φ ∣_ U₂) x) ∈ U₁
    have := congrArg (fun g => g.base x) h₁
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at this
    rw [this]
    exact ((φ ⁻¹ᵁ U₂).ι x).2
  have hβ : Set.range (ψ ∣_ U₁).base ⊆ Set.range (φ ⁻¹ᵁ U₂).ι.base := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    change φ ((ψ ∣_ U₁) x) ∈ U₂
    have := congrArg (fun g => g.base x) h₂
    simp only [Scheme.Hom.comp_base, TopCat.comp_app] at this
    rw [this]
    exact ((ψ ⁻¹ᵁ U₁).ι x).2
  let α := IsOpenImmersion.lift (ψ ⁻¹ᵁ U₁).ι (φ ∣_ U₂) hα
  let β := IsOpenImmersion.lift (φ ⁻¹ᵁ U₂).ι (ψ ∣_ U₁) hβ
  have hαι : α ≫ (ψ ⁻¹ᵁ U₁).ι = φ ∣_ U₂ := IsOpenImmersion.lift_fac _ _ _
  have hβι : β ≫ (φ ⁻¹ᵁ U₂).ι = ψ ∣_ U₁ := IsOpenImmersion.lift_fac _ _ _
  have hαβ : α ≫ β = 𝟙 _ := by
    rw [← cancel_mono ((φ ⁻¹ᵁ U₂).ι ≫ U₁.ι), Category.id_comp, Category.assoc,
      reassoc_of% hβι, morphismRestrict_ι, reassoc_of% hαι, h₁]
  have hβα : β ≫ α = 𝟙 _ := by
    rw [← cancel_mono ((ψ ⁻¹ᵁ U₁).ι ≫ U₂.ι), Category.id_comp, Category.assoc,
      reassoc_of% hαι, morphismRestrict_ι, reassoc_of% hβι, h₂]
  have : IsIso α := ⟨β, hαβ, hβα⟩
  have hfac : (φ ⁻¹ᵁ U₂).ι ≫ φ = α ≫ (ψ ⁻¹ᵁ U₁).ι ≫ U₂.ι := by
    rw [reassoc_of% hαι, morphismRestrict_ι]
  refine ⟨by rw [hfac]; infer_instance, ?_⟩
  rw [hfac, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    (ConcreteCategory.bijective_of_isIso α.base).2.range_eq, Set.image_univ]

end Langlands.AbelianScheme.TranslationExtension
