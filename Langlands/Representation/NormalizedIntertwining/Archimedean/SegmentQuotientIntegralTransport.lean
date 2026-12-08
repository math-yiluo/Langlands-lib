import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientChamber
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientRefinement

/-! # Transport of the integral comparison to the reversed segment data -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] [MeasurableSpace F] {N : ℕ}

/-- In the coarse convergence chamber, a fine integral determines a coarse integral
commuting with the two given maps. -/
def IsIntegralComparison {B C : BlockShape N} (μ : AdditiveHaarMeasure F)
    (J : Blocks F B) (ρ : Blocks F C)
    (τ : Equiv.Perm (Fin B.length)) (σ : Equiv.Perm (Fin C.length))
    (φ : (Fin B.length → ℂ) → Fin C.length → ℂ)
    (E₁ : ∀ t, InducedMap J t ρ (φ t))
    (E₂ : ∀ t, InducedMap (permutedBlocks τ J) (permutedParameter τ t)
      (permutedBlocks σ ρ) (permutedParameter σ (φ t))) : Prop :=
  ∃ b : ℝ, ∀ t : Fin B.length → ℂ,
    (∀ ij ∈ permutationInversions B.length τ, b < (t ij.1 - t ij.2).re) →
    ∀ A', IsIntertwiningIntegral μ σ ρ (φ t) A' →
      ∃ A, IsIntertwiningIntegral μ τ J t A ∧
        ∀ f, (E₂ t).1 (A.1 f) = A'.1 ((E₁ t).1 f)

set_option backward.isDefEq.respectTransparency false in
/-- Transport the target map, its compact chart and the integral comparison when the
fine data are reidentified. The source maps are compared as maps of scalar functions. -/
theorem exists_integralComparison_of_fine_eq {B C D : BlockShape N}
    (μ : AdditiveHaarMeasure F) (J : Blocks F B) (τ : Equiv.Perm (Fin B.length))
    {ρ : Blocks F C} {δ : Blocks F D}
    {σ : Equiv.Perm (Fin C.length)} {σ' : Equiv.Perm (Fin D.length)}
    {φ : (Fin B.length → ℂ) → Fin C.length → ℂ}
    {ψ : (Fin B.length → ℂ) → Fin D.length → ℂ}
    (hC : C = D) (hρ : HEq ρ δ) (hσ : HEq σ σ') (hφ : HEq φ ψ)
    (E₁ : ∀ t, InducedMap J t ρ (φ t))
    (D₁ : ∀ t, InducedMap J t δ (ψ t))
    (h₁ : ∀ t f, ((E₁ t).1 f).val = ((D₁ t).1 f).val)
    (D₂ : ∀ t, InducedMap (permutedBlocks τ J) (permutedParameter τ t)
      (permutedBlocks σ' δ) (permutedParameter σ' (ψ t)))
    (d₂ : CompactChart F (permutedShape B τ) →ₗ[ℂ] CompactChart F (permutedShape D σ'))
    (hd₂ : ∀ t f, compactRestriction ((D₂ t).1 f) = d₂ (compactRestriction f))
    (hinj₂ : ∀ t, Function.Injective (D₂ t).1)
    (hI : IsIntegralComparison μ J δ τ σ' ψ D₁ D₂) :
    ∃ (E₂ : ∀ t, InducedMap (permutedBlocks τ J) (permutedParameter τ t)
          (permutedBlocks σ ρ) (permutedParameter σ (φ t)))
      (e₂ : CompactChart F (permutedShape B τ) →ₗ[ℂ] CompactChart F (permutedShape C σ)),
      (∀ t f, compactRestriction ((E₂ t).1 f) = e₂ (compactRestriction f)) ∧
      (∀ t, Function.Injective (E₂ t).1) ∧ IsIntegralComparison μ J ρ τ σ φ E₁ E₂ := by
  cases hC
  cases hρ
  cases hσ
  cases hφ
  have hE : E₁ = D₁ := by
    funext t
    apply Subtype.ext
    ext f g
    exact congrFun (h₁ t f) g
  exact ⟨D₂, d₂, hd₂, hinj₂, hE.symm ▸ hI⟩

variable {m : ℕ} (n k : Fin m → ℕ) (x : Fin m → ℝ)
  (τ : Equiv.Perm (Fin m)) (w' : Equiv.Perm (Fin (∑ i, (k i + 1))))
  (π : ∀ i, Block F (n i + 1)) (J : Blocks F (segmentBlockShape n k))

local notation "B₀" => segmentBlockShape n k
local notation "C₀" => reversedSegmentShape n k w'
local notation "D₀" => BlockShape.flatten B₀ (segmentRefinement n k)
local notation "σ" => refinedPermutation B₀ (segmentRefinement n k) τ
local notation "φ" => reversedQuotientSegmentParameter n k x w'
local notation "ψ" => refinedParameter B₀ (segmentRefinement n k) (reversedSegmentOffset k x)
local notation "ρ" => reversedSegmentBlocks n k w' π
local notation "δ" => segmentBlocks k π

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- An integral comparison in the flattened refinement gives the comparison for the
restored and reversed segment data whenever the source embedding acts by the same functions. -/
theorem exists_segmentQuotientIntegralComparison_of_refinement
    (μ : AdditiveHaarMeasure F)
    (E₁ : ∀ t : Fin m → ℂ, InducedMap J t ρ (φ t))
    (D₁ : ∀ t : Fin m → ℂ, InducedMap J t δ (ψ t))
    (h₁ : ∀ t f, ((E₁ t).1 f).val = ((D₁ t).1 f).val)
    (D₂ : ∀ t : Fin m → ℂ, InducedMap (permutedBlocks (B := B₀) τ J)
      (permutedParameter (B := B₀) τ t)
      (permutedBlocks (B := D₀) σ δ) (permutedParameter (B := D₀) σ (ψ t)))
    (d₂ : CompactChart F (permutedShape B₀ τ) →ₗ[ℂ] CompactChart F (permutedShape D₀ σ))
    (hd₂ : ∀ t f, compactRestriction ((D₂ t).1 f) = d₂ (compactRestriction f))
    (hinj₂ : ∀ t, Function.Injective (D₂ t).1)
    (hI : IsIntegralComparison (B := B₀) (C := D₀) μ J δ τ σ ψ D₁ D₂) :
    ∃ (E₂ : ∀ t : Fin m → ℂ, InducedMap (permutedBlocks (B := B₀) τ J)
          (permutedParameter (B := B₀) τ t)
          (permutedBlocks (B := C₀) σ ρ) (permutedParameter (B := C₀) σ (φ t)))
      (e₂ : CompactChart F (permutedShape B₀ τ) →ₗ[ℂ] CompactChart F (permutedShape C₀ σ)),
      (∀ t f, compactRestriction ((E₂ t).1 f) = e₂ (compactRestriction f)) ∧
      (∀ t, Function.Injective (E₂ t).1) ∧
      IsIntegralComparison (B := B₀) (C := C₀) μ J ρ τ σ φ E₁ E₂ :=
  exists_integralComparison_of_fine_eq (B := B₀) (C := C₀) (D := D₀) μ J τ
    (reversedSegmentShape_eq n k w') (reversedSegmentBlocks_heq n k w' π) HEq.rfl
    (heq_of_eq (funext (reversedQuotientSegmentParameter_eq_refinedParameter n k x w')))
    E₁ D₁ h₁ D₂ d₂ hd₂ hinj₂ hI

end Langlands.NormalizedIntertwining.Archimedean
