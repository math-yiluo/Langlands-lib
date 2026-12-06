import Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized
import Langlands.Representation.Archimedean.RealPairLFactorRegularityProof
import Langlands.Representation.Archimedean.ComplexPairLFactorRegularityProof

/-! # Scalar normalization of archimedean meromorphic presentations -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

private theorem differentiable_parameter_product {m : ℕ} {ι : Type} [DecidableEq ι]
    (I : Finset ι) {f : ι → (Fin m → ℂ) → ℂ} (hf : ∀ i ∈ I, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun t => ∏ i ∈ I, f i t) := by
  intro t
  exact (HasFDerivAt.finsetProd (g' := fun i => fderiv ℂ (f i) t)
    fun i hi => (hf i hi t).hasFDerivAt).differentiableAt

theorem normalizingNumerator_differentiable {m : ℕ} (σ : Equiv.Perm (Fin m))
    (ds : Fin m → List S.Param) :
    Differentiable ℂ (normalizingNumerator S σ ds) := by
  unfold normalizingNumerator
  refine differentiable_parameter_product _ fun ij _ => ?_
  have hone : Differentiable ℂ (fun _ : Fin m → ℂ => (1 : ℂ)) :=
    differentiable_const (1 : ℂ)
  have hdiff : Differentiable ℂ (fun s : Fin m → ℂ => 1 + s ij.1 - s ij.2) :=
    (hone.add (differentiable_apply ij.1)).sub (differentiable_apply ij.2)
  exact (S.pairL (ds ij.1) ((ds ij.2).map S.dual)).entire.comp hdiff

theorem normalizingDenominator_differentiable {m : ℕ} (σ : Equiv.Perm (Fin m))
    (ds : Fin m → List S.Param) (a : Fˣ)
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ))) :
    Differentiable ℂ (normalizingDenominator S σ ds a) := by
  unfold normalizingDenominator
  refine differentiable_parameter_product _ fun ij _ => ?_
  have hdiff : Differentiable ℂ (fun s : Fin m → ℂ => s ij.1 - s ij.2) :=
    (differentiable_apply ij.1).sub (differentiable_apply ij.2)
  exact ((S.pairL (ds ij.1) ((ds ij.2).map S.dual)).entire.mul
    (hε (ds ij.1) ((ds ij.2).map S.dual))).comp hdiff

theorem realPairEpsilon_differentiable (a : ℝˣ) (xs ys : List realParameterSystem.Param) :
    Differentiable ℂ (fun z => (realParameterSystem.pairEpsilon xs ys a z : ℂ)) :=
  differentiable_realEpsilon _ _ _ _

theorem complexPairEpsilon_differentiable (a : ℂˣ)
    (xs ys : List complexParameterSystem.Param) :
    Differentiable ℂ (fun z => (complexParameterSystem.pairEpsilon xs ys a z : ℂ)) :=
  differentiable_complexEpsilon _ _ _ _

private theorem normalizingFactors_ne_zero {m : ℕ} (σ : Equiv.Perm (Fin m))
    (ds : Fin m → List S.Param) (s : Fin m → ℂ)
    (hL : ∀ i j z, 0 < z.re →
      (S.pairL (ds i) ((ds j).map S.dual)).denominator z ≠ 0) :
    ((∀ ij ∈ permutationInversions m σ, 0 ≤ (s ij.1 - s ij.2).re) →
      normalizingNumerator S σ ds s ≠ 0) ∧
    ((∀ ij ∈ permutationInversions m σ, 0 < (s ij.1 - s ij.2).re) →
      ∀ a, normalizingDenominator S σ ds a s ≠ 0) := by
  constructor
  · intro hs
    refine Finset.prod_ne_zero_iff.mpr fun ij hij => hL ij.1 ij.2 _ ?_
    rw [add_sub_assoc, Complex.add_re, Complex.one_re]
    exact add_pos_of_pos_of_nonneg zero_lt_one (hs ij hij)
  · intro hs a
    exact Finset.prod_ne_zero_iff.mpr fun ij hij =>
      mul_ne_zero (hL ij.1 ij.2 _ (hs ij hij)) (S.pairEpsilon _ _ _ _).ne_zero

/-- For real tempered parameters the numerator factor is nonzero on the closed inversion cone,
and the denominator factor is nonzero on the strict cone. -/
theorem realNormalizingFactors_ne_zero_of_tempered {m : ℕ} (σ : Equiv.Perm (Fin m))
    (ds : Fin m → List realParameterSystem.Param) (s : Fin m → ℂ)
    (hds : ∀ i x, x ∈ ds i → realParameterSystem.exponentRe x = 0) :
    ((∀ ij ∈ permutationInversions m σ, 0 ≤ (s ij.1 - s ij.2).re) →
      normalizingNumerator realParameterSystem σ ds s ≠ 0) ∧
    ((∀ ij ∈ permutationInversions m σ, 0 < (s ij.1 - s ij.2).re) →
      ∀ a, normalizingDenominator realParameterSystem σ ds a s ≠ 0) := by
  apply normalizingFactors_ne_zero
  intro i j z hz
  apply realPairLFactorRightHalfPlaneRegularity
  intro x hx y hy
  obtain ⟨y₀, hy₀, he⟩ := List.mem_map.mp hy
  subst y
  have hxzero : realBlockExponent x = 0 := hds i x hx
  have hyzero : realBlockExponent y₀ = 0 := hds j y₀ hy₀
  have hdual : realBlockExponent (realParameterSystem.dual y₀) = -realBlockExponent y₀ := by
    cases y₀ <;> rfl
  simpa only [hxzero, hdual, hyzero, neg_zero, add_zero] using hz

/-- For complex tempered parameters the numerator factor is nonzero on the closed inversion
cone, and the denominator factor is nonzero on the strict cone. -/
theorem complexNormalizingFactors_ne_zero_of_tempered {m : ℕ} (σ : Equiv.Perm (Fin m))
    (ds : Fin m → List complexParameterSystem.Param) (s : Fin m → ℂ)
    (hds : ∀ i x, x ∈ ds i → complexParameterSystem.exponentRe x = 0) :
    ((∀ ij ∈ permutationInversions m σ, 0 ≤ (s ij.1 - s ij.2).re) →
      normalizingNumerator complexParameterSystem σ ds s ≠ 0) ∧
    ((∀ ij ∈ permutationInversions m σ, 0 < (s ij.1 - s ij.2).re) →
      ∀ a, normalizingDenominator complexParameterSystem σ ds a s ≠ 0) := by
  apply normalizingFactors_ne_zero
  intro i j z hz
  apply complexPairLFactorRightHalfPlaneRegularity
  intro x hx y hy
  obtain ⟨y₀, hy₀, he⟩ := List.mem_map.mp hy
  subst y
  have hx₀ : x.exponent.re = 0 := hds i x hx
  have hyzero : y₀.exponent.re = 0 := hds j y₀ hy₀
  change 0 < z.re + x.exponent.re + (-y₀.exponent).re
  simpa only [Complex.neg_re, hx₀, hyzero, neg_zero, add_zero] using hz

variable {N : ℕ} {B : BlockShape N} {π : Blocks F B} {σ : Equiv.Perm (Fin B.length)}
  {ds : Fin B.length → List S.Param} {a : Fˣ}

/-- Multiply a meromorphic presentation by the scalar reciprocal of the normalizing factor.
The new denominator is the product of the old one and the numerator of the normalizing
factor. The new numerators are scaled by the denominator of the normalizing factor. -/
def normalizePresentation
    (P₀ : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (h : ∃ t, normalizingNumerator S σ ds t ≠ 0 ∧ P₀.IsRegularAt t) :
    MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ) where
  den t := normalizingNumerator S σ ds t * P₀.den t
  den_differentiable := (normalizingNumerator_differentiable σ ds).mul P₀.den_differentiable
  den_ne_zero := by
    obtain ⟨t, hnum, hden⟩ := h
    exact ⟨t, mul_ne_zero hnum hden⟩
  chartNumerator t := normalizingDenominator S σ ds a t • P₀.chartNumerator t
  chartNumerator_differentiable φ k m := by
    change Differentiable ℂ (fun t =>
      normalizingDenominator S σ ds a t * P₀.chartNumerator t φ k m)
    exact (normalizingDenominator_differentiable σ ds a hε).mul
      (P₀.chartNumerator_differentiable φ k m)
  num t := normalizingDenominator S σ ds a t • P₀.num t
  chart t f := by
    change compactRestriction (((normalizingDenominator S σ ds a t) • (P₀.num t).1) f) =
      normalizingDenominator S σ ds a t • P₀.chartNumerator t (compactRestriction f)
    rw [LinearMap.smul_apply, map_smul, P₀.chart]

theorem normalizePresentation_isNormalized
    {P₀ : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hds : IsBlockParameters S π ds)
    (hP₀ : IsUnnormalizedPresentation (S.selfDualMeasure a) σ π P₀)
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (h : ∃ t, normalizingNumerator S σ ds t ≠ 0 ∧ P₀.IsRegularAt t) :
    IsNormalizedPresentation S a σ π (normalizePresentation P₀ hε h) := by
  refine ⟨ds, P₀, hds, hP₀, fun t => ?_⟩
  change (_ : ℂ) • (normalizingDenominator S σ ds a t • P₀.num t) = _
  rw [smul_smul]
  rfl

theorem normalizePresentation_value
    (P₀ : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (h : ∃ t, normalizingNumerator S σ ds t ≠ 0 ∧ P₀.IsRegularAt t) (s : Fin B.length → ℂ) :
    (normalizePresentation P₀ hε h).value s =
      ((normalizingNumerator S σ ds s)⁻¹ * normalizingDenominator S σ ds a s) • P₀.value s := by
  simp only [normalizePresentation, MeromorphicFamily.value, mul_inv, smul_smul]
  congr 1
  ring

/-- A regular unnormalized presentation gives a regular normalized presentation at a point
where the numerator of the normalizing factor is nonzero. -/
theorem normalizedHolomorphicAt_of_unnormalized
    {P₀ : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)} {s : Fin B.length → ℂ}
    (hds : IsBlockParameters S π ds) (hP₀ : IsUnnormalizedPresentation (S.selfDualMeasure a) σ π P₀)
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hs : P₀.IsRegularAt s) (hnum : normalizingNumerator S σ ds s ≠ 0) :
    IsNormalizedHolomorphicAt S a σ π s := by
  have h : ∃ t, normalizingNumerator S σ ds t ≠ 0 ∧ P₀.IsRegularAt t := ⟨s, hnum, hs⟩
  exact ⟨normalizePresentation P₀ hε h, normalizePresentation_isNormalized hds hP₀ hε h,
    mul_ne_zero hnum hs⟩

end Langlands.NormalizedIntertwining.Archimedean
