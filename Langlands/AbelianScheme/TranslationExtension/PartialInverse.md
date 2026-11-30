# Morphisms on open subschemes that are inverse to each other

The module `Langlands.AbelianScheme.TranslationExtension.PartialInverse` proves
`isOpenImmersion_of_restrict_inverse`. Let `U₁` and `U₂` be open subschemes of a scheme
`T`, and let `φ : U₁ ⟶ T` and `ψ : U₂ ⟶ T` be morphisms such that `ψ ∘ φ` is the inclusion
on `φ⁻¹(U₂)` and `φ ∘ ψ` is the inclusion on `ψ⁻¹(U₁)`. Then the restriction of `φ` to
`φ⁻¹(U₂)` is an open immersion, and its image is the image of `ψ⁻¹(U₁)` in `T`.

The proof lifts the restrictions `φ|φ⁻¹(U₂)` and `ψ|ψ⁻¹(U₁)` to morphisms
`α : φ⁻¹(U₂) ⟶ ψ⁻¹(U₁)` and `β : ψ⁻¹(U₁) ⟶ φ⁻¹(U₂)` (the hypotheses show that the images
land there), checks `α ≫ β = 𝟙` and `β ≫ α = 𝟙` after composing with the open immersions
into `T`, and writes `φ` on `φ⁻¹(U₂)` as the isomorphism `α` followed by the inclusion of
`ψ⁻¹(U₁)`.

In the construction of the birational group law
(`Langlands.AbelianScheme.TranslationExtension.GroupLaw`) the lemma is applied to the
translations `(x, y) ↦ (x, x y)` and `(x, y) ↦ (x, x⁻¹ y)` of `X ×_R X`.
