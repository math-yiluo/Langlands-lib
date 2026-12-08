import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientIntertwining
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesSegmentInputs

/-!
# Comparison inputs for the operator on segment quotients

The comparison in Mœglin–Waldspurger, §I.10, uses induction in stages for the
intertwining integral and multiplicativity of the normalizing factors.
The statements below give these inputs on the same induced modules and
parameters as `SegmentQuotientIntertwiningAtPointFor`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Scalar comparison for the permutation of whole segments. -/
def SegmentQuotientScalarComparison (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) (c : Fˣ) {m : ℕ} (n k : Fin m → ℕ)
    (π : ∀ i, Block F (n i + 1)) (x : Fin m → ℝ) (J : Blocks F (segmentBlockShape n k))
    (τ : Equiv.Perm (Fin m)) (w' : Equiv.Perm (Fin (∑ i, (k i + 1)))) : Prop :=
  let σ := refinedPermutation (segmentBlockShape n k)
    (fun i => BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos) τ
  let μ : (Fin m → ℂ) → Fin m → ℂ := fun t i => t i + ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)
  let S₀ := segmentShape n k
  let w := segmentReversal k
  let π' := permutedBlocks (B := S₀) w'⁻¹ (segmentBlocks k π)
  let lam' : (Fin m → ℂ) → Fin (permutedShape S₀ w'⁻¹).length → ℂ :=
    fun t => permutedParameter (B := S₀) w'⁻¹ (segmentParameter k (μ t))
  let S₂ := permutedShape (permutedShape S₀ w'⁻¹) w'
  let ρ := permutedBlocks (B := permutedShape S₀ w'⁻¹) w' π'
  let lam : (Fin m → ℂ) → Fin S₂.length → ℂ :=
    fun t => permutedParameter (B := permutedShape S₀ w'⁻¹) w' (lam' t)
  let S₃ := permutedShape S₂ w
  let wρ := permutedBlocks (B := S₂) w ρ
  let wlam : (Fin m → ℂ) → Fin S₃.length → ℂ := fun t => permutedParameter (B := S₂) w (lam t)
  ∀ ds es, IsBlockParameters S (B := segmentBlockShape n k) J ds →
    IsBlockParameters S (B := S₃) wρ es →
    ∃ u : (Fin m → ℂ) → ℂ, Differentiable ℂ u ∧ (∀ t, u t ≠ 0) ∧
      (∀ t, normalizingNumerator S τ ds t = normalizingNumerator S σ es (wlam t)) ∧
      ∀ t, normalizingDenominator S σ es c (wlam t) = u t * normalizingDenominator S τ ds c t

/-- The induction-in-stages and normalizing-factor comparisons for a permutation of whole
segments. The first uses embeddings in the compact picture and transports presentations of the
unnormalized operator. The second compares the entire factors, allowing a nowhere vanishing
entire multiplier in the normalizing denominator. -/
def SegmentQuotientComparisonFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (c : Fˣ) (m : ℕ) (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1)),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (π i) t) →
    ∀ (x : Fin m → ℝ) (J : Blocks F (segmentBlockShape n k)),
    (∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (x i)) →
    ∀ (τ : Equiv.Perm (Fin m)) (w' : Equiv.Perm (Fin (∑ i, (k i + 1)))),
    let σ : Equiv.Perm (Fin (∑ i, (k i + 1))) := refinedPermutation (segmentBlockShape n k)
      (fun i => BlockShape.uniform (k i + 1) (n i + 1) (n i).succ_pos) τ
    let μ : (Fin m → ℂ) → Fin m → ℂ := fun t i => t i + ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)
    let S₀ := segmentShape n k
    let SJ := segmentBlockShape n k
    let w := segmentReversal k
    let π' := permutedBlocks (B := S₀) w'⁻¹ (segmentBlocks k π)
    let lam' : (Fin m → ℂ) → Fin (permutedShape S₀ w'⁻¹).length → ℂ :=
      fun t => permutedParameter (B := S₀) w'⁻¹ (segmentParameter k (μ t))
    let S₂ := permutedShape (permutedShape S₀ w'⁻¹) w'
    let ρ := permutedBlocks (B := permutedShape S₀ w'⁻¹) w' π'
    let lam : (Fin m → ℂ) → Fin S₂.length → ℂ :=
      fun t => permutedParameter (B := permutedShape S₀ w'⁻¹) w' (lam' t)
    let S₃ := permutedShape S₂ w
    let wρ := permutedBlocks (B := S₂) w ρ
    let wlam : (Fin m → ℂ) → Fin S₃.length → ℂ := fun t => permutedParameter (B := S₂) w (lam t)
    let H₂ := IsRestrictedPresentation (IsNormalizedPresentation S c (B := S₂) w ρ) lam
    (∃ (E₁ : ∀ t : Fin m → ℂ, InducedMap (B := SJ) J t (B' := S₃) wρ (wlam t))
       (E₂ : ∀ t : Fin m → ℂ, InducedMap (permutedBlocks (B := SJ) τ J)
          (permutedParameter (B := SJ) τ t) (permutedBlocks (B := S₃) σ wρ)
          (permutedParameter (B := S₃) σ (wlam t)))
       (e₁ : CompactChart F SJ →ₗ[ℂ] CompactChart F S₃)
       (e₂ : CompactChart F (permutedShape SJ τ) →ₗ[ℂ] CompactChart F (permutedShape S₃ σ)),
       (∀ t f, compactRestriction ((E₁ t).1 f) = e₁ (compactRestriction f)) ∧
       (∀ t f, compactRestriction ((E₂ t).1 f) = e₂ (compactRestriction f)) ∧
       (∀ t, Function.Injective (E₁ t).1) ∧ (∀ t, Function.Injective (E₂ t).1) ∧
       (∀ t A₂, IsValueAt H₂ t A₂ → LinearMap.range (E₁ t).1 = LinearMap.range A₂.1) ∧
       ∀ U', IsUnnormalizedPresentation (S.selfDualMeasure c) (B := S₃) σ wρ U' →
         ∃ U, IsUnnormalizedPresentation (S.selfDualMeasure c) (B := SJ) τ J U ∧
           (∀ t, U.den t = U'.den (wlam t)) ∧
           ∀ t f, (E₂ t).1 ((U.num t).1 f) = (U'.num (wlam t)).1 ((E₁ t).1 f)) ∧
    SegmentQuotientScalarComparison F S c n k π x J τ w'

/-- The two comparison inputs for `GL_N(ℝ)` and `GL_N(ℂ)`. -/
def SegmentQuotientComparisonStatement : Prop :=
  SegmentQuotientComparisonFor ℝ realParameterSystem ∧
    SegmentQuotientComparisonFor ℂ complexParameterSystem

/-- Segment realization and the operator comparisons imply the pointwise result of §I.10. -/
def SegmentQuotientIntertwiningAtPointReductionStatement : Prop :=
  DiscreteSeriesSegmentRealizationStatement → SegmentQuotientComparisonStatement →
    SegmentQuotientIntertwiningAtPointStatement

end Langlands.NormalizedIntertwining.Archimedean

