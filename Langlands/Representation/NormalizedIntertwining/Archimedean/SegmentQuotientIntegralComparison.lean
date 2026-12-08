import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesSegmentInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientChamber

/-!
# The convergent intertwining integral for segment quotients

The comparison in Mœglin–Waldspurger (1989), §I.10, uses the identification
of the integrals for a permutation of whole segments under induction in
stages. This module states that identification on a coarse convergence
chamber with the source image prescribed by the segment reversal.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In the compact picture, the embeddings of the source and permuted segment
quotients are fixed as the outer twists vary. The source embedding has the
image of the segment reversal, and the embeddings give a square for the
unnormalized integral on a sufficiently far coarse chamber. -/
def SegmentQuotientIntegralComparisonFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (c : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (π i) t) →
    ∀ (x : Fin m → ℝ) (J : Blocks F (segmentBlockShape n k)),
    (∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (x i)) →
    ∀ (τ : Equiv.Perm (Fin m)) (w' : Equiv.Perm (Fin (∑ i, (k i + 1)))),
    let B := segmentBlockShape n k
    let σ := refinedPermutation B (segmentRefinement n k) τ
    let μ : (Fin m → ℂ) → Fin m → ℂ := fun t i => t i + ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)
    let S₀ := segmentShape n k
    let w := segmentReversal k
    let π' := permutedBlocks (B := S₀) w'⁻¹ (segmentBlocks k π)
    let lam' := fun t => permutedParameter (B := S₀) w'⁻¹ (segmentParameter k (μ t))
    let S₂ := permutedShape (permutedShape S₀ w'⁻¹) w'
    let ρ := permutedBlocks (B := permutedShape S₀ w'⁻¹) w' π'
    let lam := fun t => permutedParameter (B := permutedShape S₀ w'⁻¹) w' (lam' t)
    let C := permutedShape S₂ w
    let ρ' := permutedBlocks (B := S₂) w ρ
    let φ := reversedQuotientSegmentParameter n k x w'
    let H₂ := IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₂) w ρ) lam
    ∃ (E₁ : ∀ t : Fin m → ℂ, InducedMap (B := B) J t (B' := C) ρ' (φ t))
      (E₂ : ∀ t : Fin m → ℂ, InducedMap
        (B := permutedShape B τ) (permutedBlocks (B := B) τ J) (permutedParameter (B := B) τ t)
        (B' := permutedShape C σ) (permutedBlocks (B := C) σ ρ')
        (permutedParameter (B := C) σ (φ t)))
      (e₁ : CompactChart F B →ₗ[ℂ] CompactChart F C)
      (e₂ : CompactChart F (permutedShape B τ) →ₗ[ℂ] CompactChart F (permutedShape C σ)),
      (∀ t f, compactRestriction ((E₁ t).1 f) = e₁ (compactRestriction f)) ∧
      (∀ t f, compactRestriction ((E₂ t).1 f) = e₂ (compactRestriction f)) ∧
      (∀ t, Function.Injective (E₁ t).1) ∧ (∀ t, Function.Injective (E₂ t).1) ∧
      (∀ t A₂, IsValueAt H₂ t A₂ → LinearMap.range (E₁ t).1 = LinearMap.range A₂.1) ∧
      ∃ b : ℝ, ∀ t : Fin m → ℂ,
        (∀ ij ∈ permutationInversions m τ, b < (t ij.1 - t ij.2).re) →
        ∀ A', IsIntertwiningIntegral (S.selfDualMeasure c) (B := C) σ ρ' (φ t) A' →
          ∃ A, IsIntertwiningIntegral (S.selfDualMeasure c) (B := B) τ J t A ∧
            ∀ f, (E₂ t).1 (A.1 f) = A'.1 ((E₁ t).1 f)

/-- The convergence-chamber comparison for the real and complex parameter systems. -/
def SegmentQuotientIntegralComparisonStatement : Prop :=
  SegmentQuotientIntegralComparisonFor ℝ realParameterSystem ∧
    SegmentQuotientIntegralComparisonFor ℂ complexParameterSystem

end Langlands.NormalizedIntertwining.Archimedean
