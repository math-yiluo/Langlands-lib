import Langlands.AlgebraicGeometry.AffineDeRhamRefinementPullback
import Langlands.AlgebraicGeometry.AffineCechDeRhamTrivializingRefinement
import Langlands.AlgebraicGeometry.AffineCechDeRhamChernTensor

/-! # First Chern classes that are odd under two involutions -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open Langlands.AlgebraicGeometry.Picard

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  [Smooth f] [IsSeparated f] [CompactSpace X]
  {κ : Type u} [Finite κ]
  (E : SheafOfModules.free (R := X.ringCatSheaf) κ ≅ Langlands.Scheme.relativeDifferentials f)
  (W : Scheme.AffineOpenCover.{u} X) [Finite W.I₀]
  (σ₁ σ₂ : X ⟶ X) (hσ₁ : σ₁ ≫ f = f) (hσ₂ : σ₂ ≫ f = f)
  (h₁ : σ₁ ≫ σ₁ = 𝟙 X) (h₂ : σ₂ ≫ σ₂ = 𝟙 X) (h₁₂ : σ₁ ≫ σ₂ = σ₂ ≫ σ₁)
  (τ₁ τ₂ : W.I₀ → W.I₀) (hτ₁ : Function.Involutive τ₁) (hτ₂ : Function.Involutive τ₂)
  (hτ₁₂ : τ₁ ∘ τ₂ = τ₂ ∘ τ₁)
  (c₁ : ∀ j, coverOpens W j ≤ σ₁ ⁻¹ᵁ coverOpens W (τ₁ j))
  (c₂ : ∀ j, coverOpens W j ≤ σ₂ ⁻¹ᵁ coverOpens W (τ₂ j))
  (L : LineBundle X)

omit [CompactSpace X] in
/-- The pullback of a first Chern class along a map whose pullback of the line
bundle is inverse to it is the negative class. -/
lemma exteriorCechH2Pullback_firstChernClass_of_inverse {V : Scheme.AffineOpenCover.{u} X}
    [Finite V.I₀] (σ : X ⟶ X) (hσ : σ ≫ f = f) (τ : V.I₀ → V.I₀)
    (hτ : ∀ j, coverOpens V j ≤ σ ⁻¹ᵁ coverOpens V (τ j)) (e : CoverTrivialization V L)
    (α : Langlands.Scheme.Modules.tensorObj ((LineBundle.pullback σ).obj L).obj L.obj ≅
      (LineBundle.trivial X).obj) :
    exteriorCechH2Pullback σ hσ τ hτ (firstChernClass f V L e) = -firstChernClass f V L e := by
  rw [firstChernClass_pullback]
  rw [firstChernClass_inverse f V (CoverTrivialization.pullback σ τ hτ e) e α, neg_neg]

include E hτ₁ hτ₂ hτ₁₂ h₁ h₂ h₁₂ in
/-- On a finite affine cover stable under two commuting involutions, each of
which pulls a line bundle back to an inverse of it, the first Chern class
transported from a trivializing refinement is odd under both involutions. -/
theorem exists_odd_firstChernClass
    (hL₁ : Nonempty (Langlands.Scheme.Modules.tensorObj ((LineBundle.pullback σ₁).obj L).obj L.obj ≅
      (LineBundle.trivial X).obj))
    (hL₂ : Nonempty (Langlands.Scheme.Modules.tensorObj ((LineBundle.pullback σ₂).obj L).obj L.obj ≅
      (LineBundle.trivial X).obj)) :
    ∃ (c : H2 f W) (V : Scheme.AffineOpenCover.{u} X) (_ : Finite V.I₀) (ρ : V.I₀ → W.I₀)
      (hρ : ∀ i, coverOpens V i ≤ coverOpens W (ρ i)) (e : CoverTrivialization V L),
      refinementH2 f W V ρ hρ c = firstChernClass f V L e ∧
      exteriorCechH2Pullback σ₁ hσ₁ τ₁ c₁ c = -c ∧
      exteriorCechH2Pullback σ₂ hσ₂ τ₂ c₂ c = -c := by
  obtain ⟨V, ρ, τ₁', τ₂', hfin, hρ, c₁', c₂', hc₁, hc₂, ⟨e⟩⟩ :=
    exists_symmetricTrivializingRefinement W σ₁ σ₂ h₁ h₂ h₁₂ τ₁ τ₂ hτ₁ hτ₂ hτ₁₂ c₁ c₂ L
  have hbij := refinementH2_bijective f W V ρ hρ E
  obtain ⟨c, hc⟩ := hbij.2 (firstChernClass f V L e)
  refine ⟨c, V, hfin, ρ, hρ, e, hc, ?_, ?_⟩
  · apply hbij.1
    rw [refinementH2_exteriorCechH2Pullback f W V ρ hρ σ₁ hσ₁ τ₁ c₁ τ₁' c₁' hc₁, hc, map_neg, hc]
    exact exteriorCechH2Pullback_firstChernClass_of_inverse f L σ₁ hσ₁ τ₁' c₁' e hL₁.some
  · apply hbij.1
    rw [refinementH2_exteriorCechH2Pullback f W V ρ hρ σ₂ hσ₂ τ₂ c₂ τ₂' c₂' hc₂, hc, map_neg, hc]
    exact exteriorCechH2Pullback_firstChernClass_of_inverse f L σ₂ hσ₂ τ₂' c₂' e hL₂.some

end Langlands.AlgebraicGeometry.AffineCechDeRham
