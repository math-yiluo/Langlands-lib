import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointSegmentPairFactors

/-!
# Normalized regularity from the boundary denominator

An unnormalized presentation with the low boundary denominator gives a
normalized presentation with the high boundary denominator for a single
inversion. The normalization scales the numerator by the epsilon factor.
-/

open scoped BigOperators

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.Global.RankinSelbergGlobal.RealLocalJacquet (dualBlock)

/-- For a single inversion, the low boundary denominator of the unnormalized
presentation and the pair L-factor identity give normalized holomorphy at
unseparated endpoints. -/
def DiscreteSeriesSegmentPairHolomorphyFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ {N : ℕ} {B : BlockShape N} {σ : Equiv.Perm (Fin B.length)} {π : Blocks F B}
    {ds : Fin B.length → List S.Param} (a : Fˣ) (i j : Fin B.length) (r s : ℕ)
    (D : ℂ → ℂ) (x : Fin B.length → ℂ)
    (P₀ : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)),
    permutationInversions B.length σ = {(i, j)} →
    IsBlockParameters S π ds →
    IsUnnormalizedPresentation (S.selfDualMeasure a) σ π P₀ →
    (∀ t, P₀.den t = segmentPairRegularizer D r s (t i - t j)) →
    SegmentPairLFactorCancellation (S.pairL (ds i) ((ds j).map S.dual)).denominator D r s →
    Differentiable ℂ D →
    (∀ z, 0 < z.re → D z ≠ 0) →
    Differentiable ℂ (fun z => (S.pairEpsilon (ds i) ((ds j).map S.dual) a z : ℂ)) →
    (¬ SegmentEndpointsSeparated ((x i).re - (r : ℝ) / 2) ((x i).re + (r : ℝ) / 2)
      ((x j).re - (s : ℝ) / 2) ((x j).re + (s : ℝ) / 2)) →
    IsNormalizedHolomorphicAt S a σ π x

theorem discreteSeriesSegmentPairHolomorphy {F : Type} [RCLike F] [MeasurableSpace F]
    {S : ParameterSystem F} : DiscreteSeriesSegmentPairHolomorphyFor F S := by
  intro N B σ π ds a i j r s D x P₀ hσ hds hP₀ hreg hL hD hDnz hε hsep
  let gap (t : Fin B.length → ℂ) := t i - t j
  let ε (t : Fin B.length → ℂ) := (S.pairEpsilon (ds i) ((ds j).map S.dual) a (gap t) : ℂ)
  let den (t : Fin B.length → ℂ) := segmentPairReducedDenominator D r s (gap t)
  have hgap : Differentiable ℂ gap := (differentiable_apply i).sub (differentiable_apply j)
  have hεgap : Differentiable ℂ ε := hε.comp hgap
  have hden : Differentiable ℂ den := by
    intro t
    dsimp only [den, segmentPairReducedDenominator]
    refine (HasFDerivAt.finsetProd (g' := fun k =>
      fderiv ℂ (fun t => D (gap t - ((r : ℂ) + (s : ℂ)) / 2 +
        ((max r s + 1 + k : ℕ) : ℂ))) t) fun k _ => ?_).differentiableAt
    exact ((hD.comp ((hgap.sub (differentiable_const _)).add (differentiable_const _))) t).hasFDerivAt
  have hnz : den x ≠ 0 := segmentPairReducedDenominator_ne_zero D hDnz r s (x i) (x j) hsep
  let P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ) :=
    { den := den
      den_differentiable := hden
      den_ne_zero := ⟨x, hnz⟩
      chartNumerator := fun t => ε t • P₀.chartNumerator t
      chartNumerator_differentiable := by
        intro φ k m
        change Differentiable ℂ (fun t => ε t * P₀.chartNumerator t φ k m)
        exact hεgap.mul (P₀.chartNumerator_differentiable φ k m)
      num := fun t => ε t • P₀.num t
      chart := by
        intro t f
        change compactRestriction (((ε t) • (P₀.num t).1) f) =
          ε t • P₀.chartNumerator t (compactRestriction f)
        rw [LinearMap.smul_apply, map_smul, P₀.chart] }
  refine ⟨P, ⟨ds, P₀, hds, hP₀, fun t => ?_⟩, hnz⟩
  let L := (S.pairL (ds i) ((ds j).map S.dual)).denominator
  have hn : normalizingNumerator S σ ds t = L (1 + gap t) := by
    simp [normalizingNumerator, hσ, L, gap, add_sub_assoc]
  have hd : normalizingDenominator S σ ds a t = L (gap t) * ε t := by
    simp [normalizingDenominator, hσ, gap, L, ε]
  change (normalizingNumerator S σ ds t * P₀.den t) • (ε t • P₀.num t) =
    (den t * normalizingDenominator S σ ds a t) • P₀.num t
  rw [hn, hd, hreg, smul_smul, ← mul_assoc]
  change (L (1 + gap t) * segmentPairRegularizer D r s (gap t) * ε t) • P₀.num t =
    (segmentPairReducedDenominator D r s (gap t) * L (gap t) * ε t) • P₀.num t
  rw [← hL (gap t), mul_comm (L (gap t))]

private theorem realPairKernel_eq_denominator (p q : RealBlock) :
    realPairKernel p q = (realPairLFactor [p] [dualBlock q]).denominator := by
  funext z
  simpa only [pairKernelProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one] using (realPairLFactor_denominator_eq_kernel [p] [q] z).symm

private theorem complexPairKernel_eq_denominator (p q : ComplexCharacterData) :
    complexPairKernel p q = (complexPairLFactor [p] [q.inverse]).denominator := by
  funext z
  simpa only [pairKernelProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one] using (complexPairLFactor_denominator_eq_kernel [p] [q] z).symm

/-- The real reciprocal singleton factor is entire and is nonzero on the
open right half-plane for tempered singleton data. -/
theorem realPairKernel_entire_and_ne_zero (p q : RealBlock)
    (hp : realBlockExponent p = 0) (hq : realBlockExponent q = 0) :
    Differentiable ℂ (realPairKernel p q) ∧ ∀ z, 0 < z.re → realPairKernel p q z ≠ 0 := by
  rw [realPairKernel_eq_denominator]
  refine ⟨(realPairLFactor _ _).entire, fun z hz => ?_⟩
  have hdual : realBlockExponent (dualBlock q) = -realBlockExponent q := by cases q <;> rfl
  apply realPairLFactorRightHalfPlaneRegularity
  simpa only [List.mem_singleton, forall_eq, hp, hdual, hq, neg_zero, add_zero] using hz

/-- The complex reciprocal singleton factor is entire and is nonzero on the
open right half-plane for tempered singleton data. -/
theorem complexPairKernel_entire_and_ne_zero (p q : ComplexCharacterData)
    (hp : p.exponent.re = 0) (hq : q.exponent.re = 0) :
    Differentiable ℂ (complexPairKernel p q) ∧ ∀ z, 0 < z.re → complexPairKernel p q z ≠ 0 := by
  rw [complexPairKernel_eq_denominator]
  refine ⟨(complexPairLFactor _ _).entire, fun z hz => ?_⟩
  have hdual : q.inverse.exponent.re = -q.exponent.re := Complex.neg_re q.exponent
  apply complexPairLFactorRightHalfPlaneRegularity
  simpa only [List.mem_singleton, forall_eq, hp, hdual, hq, neg_zero, add_zero] using hz

end Langlands.NormalizedIntertwining.Archimedean
