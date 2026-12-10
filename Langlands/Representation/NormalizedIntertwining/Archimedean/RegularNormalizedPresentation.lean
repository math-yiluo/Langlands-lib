import Langlands.Representation.NormalizedIntertwining.Archimedean.OpenCellNormalized
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedPresentationExistence

/-! # Normalized archimedean presentations that are regular far to the right -/

noncomputable section

open scoped NNReal

set_option autoImplicit false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis MeasureTheory
open Langlands.Global.CuspidalPairEisenstein (blockShape)
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (swapBlocks)

section General

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- The denominator of the presentation `P` of operators for `σ` does not vanish on the
inversion region of `σ` beyond `c`: at every `s` with `Re(s_i - s_j) > c` for all inversions
`(i, j)` of `σ`. -/
def IsRegularOnInversionRegion {N : ℕ} {B : BlockShape N} {σ : Equiv.Perm (Fin B.length)}
    {π : Blocks F B} (P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (c : ℝ) : Prop :=
  ∀ s : Fin B.length → ℂ,
    (∀ ij ∈ permutationInversions B.length σ, c < (s ij.1 - s ij.2).re) → P.IsRegularAt s

/-- If the pair `L`-factors of `S` are regular in the right half-plane cut out by the exponents,
the numerator of the normalizing factor does not vanish at `s` once
`Re(s_i - s_j) > 2 E` for every inversion `(i, j)` of `σ`, where `E` is the bound
`parameterExponentBound ds` of the exponents. -/
theorem normalizingNumerator_ne_zero_of_lt
    (hL : ∀ xs ys z, (∀ x ∈ xs, ∀ y ∈ ys, 0 < z.re + S.exponentRe x + S.exponentRe y) →
      (S.pairL xs ys).denominator z ≠ 0)
    {m : ℕ} (σ : Equiv.Perm (Fin m)) (ds : Fin m → List S.Param) (s : Fin m → ℂ)
    (hs : ∀ ij ∈ permutationInversions m σ,
      2 * parameterExponentBound ds < (s ij.1 - s ij.2).re) :
    normalizingNumerator S σ ds s ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun ij hij => hL _ _ _ ?_
  intro x hx y hy
  obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
  have hx' := le_parameterExponentBound ds hx
  have hy' := le_parameterExponentBound ds hy₀
  have h₁ := neg_abs_le (S.exponentRe x)
  have h₂ := neg_abs_le (S.exponentRe (S.dual y₀))
  have h₃ := abs_nonneg (S.exponentRe (S.dual x))
  have h₄ := abs_nonneg (S.exponentRe y₀)
  have hre : (1 + s ij.1 - s ij.2).re = 1 + (s ij.1 - s ij.2).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re]
    ring
  have hlt := hs ij hij
  rw [hre]
  linarith

/-- Every inversion region `Re(s_i - s_j) > c` contains a point: `s_i = -(|c| + 1) i`. -/
theorem exists_mem_inversionRegion {m : ℕ} (σ : Equiv.Perm (Fin m)) (c : ℝ) :
    ∃ s : Fin m → ℂ, ∀ ij ∈ permutationInversions m σ, c < (s ij.1 - s ij.2).re := by
  refine ⟨fun i => ((-((|c| + 1) * ((i : ℕ) : ℝ)) : ℝ) : ℂ), fun ij hij => ?_⟩
  have hlt : (ij.1 : ℕ) < (ij.2 : ℕ) := ((mem_permutationInversions_iff _ _ _).1 hij).1
  have hdiff : (1 : ℝ) ≤ ((ij.2 : ℕ) : ℝ) - ((ij.1 : ℕ) : ℝ) := by
    have h : ((ij.1 : ℕ) : ℝ) + 1 ≤ ((ij.2 : ℕ) : ℝ) := by exact_mod_cast hlt
    linarith
  have hre : ((((-((|c| + 1) * ((ij.1 : ℕ) : ℝ)) : ℝ) : ℂ)) -
      (((-((|c| + 1) * ((ij.2 : ℕ) : ℝ)) : ℝ) : ℂ))).re =
      (|c| + 1) * (((ij.2 : ℕ) : ℝ) - ((ij.1 : ℕ) : ℝ)) := by
    simp only [Complex.sub_re, Complex.ofReal_re]
    ring
  rw [hre]
  have h1 : (|c| + 1) * 1 ≤ (|c| + 1) * (((ij.2 : ℕ) : ℝ) - ((ij.1 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left hdiff (by positivity)
  have h2 := le_abs_self c
  linarith

/-- **A normalized presentation regular far to the right.** Let `P₀`, `P'` be presentations of
the unnormalized and normalized operators for `σ` with witnesses `ds` (for `ψ_a`), and let the
`ε`-factors of `S` be entire and its pair `L`-factors regular in the right half-plane cut out by
the exponents. Then `normalizePresentation P₀` is again a normalized presentation with the same
witnesses `ds` and `P₀`, and for some `c` it is regular on the inversion region of `σ` beyond
`c` (`IsRegularOnInversionRegion`). -/
theorem exists_regular_normalizedPresentationWith
    (hε : ∀ a xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hL : ∀ xs ys z, (∀ x ∈ xs, ∀ y ∈ ys, 0 < z.re + S.exponentRe x + S.exponentRe y) →
      (S.pairL xs ys).denominator z ≠ 0)
    {a : Fˣ} {N : ℕ} {B : BlockShape N} {σ : Equiv.Perm (Fin B.length)} {π : Blocks F B}
    {ds : Fin B.length → List S.Param}
    {P₀ P' : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (h : IsNormalizedPresentationWith S a σ π ds P₀ P') :
    ∃ (P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)) (c : ℝ),
      IsNormalizedPresentationWith S a σ π ds P₀ P ∧ IsRegularOnInversionRegion P c := by
  obtain ⟨hds, hP₀, -⟩ := h
  have hP := hP₀
  obtain ⟨c₀, hc₀⟩ := hP
  have hreg : ∀ s : Fin B.length → ℂ,
      (∀ ij ∈ permutationInversions B.length σ,
        max c₀ (2 * parameterExponentBound ds) < (s ij.1 - s ij.2).re) →
      normalizingNumerator S σ ds s ≠ 0 ∧ P₀.IsRegularAt s := fun s hs =>
    ⟨normalizingNumerator_ne_zero_of_lt hL σ ds s fun ij hij =>
        lt_of_le_of_lt (le_max_right _ _) (hs ij hij),
      (hc₀ s fun ij hij => lt_of_le_of_lt (le_max_left _ _) (hs ij hij)).1⟩
  have hpt := exists_mem_inversionRegion σ (max c₀ (2 * parameterExponentBound ds))
  obtain ⟨t, ht⟩ := hpt
  have hwit : ∃ t, normalizingNumerator S σ ds t ≠ 0 ∧ P₀.IsRegularAt t := ⟨t, hreg t ht⟩
  refine ⟨normalizePresentation P₀ (hε a) hwit, max c₀ (2 * parameterExponentBound ds),
    ⟨hds, hP₀, fun s => ?_⟩, fun s hs => ?_⟩
  · change (_ : ℂ) • (normalizingDenominator S σ ds a s • P₀.num s) = _
    rw [smul_smul]
    rfl
  · obtain ⟨h₁, h₂⟩ := hreg s hs
    exact mul_ne_zero h₁ h₂

end General

section BlockSwap

variable {K : Type} [RCLike K] [MeasurableSpace K] [BorelSpace K] {r t : ℕ}

/-- **The open-cell identity with a regular normalized presentation.** For the interchange of
the two blocks of `blockShape r t`, let `P₀`, `P'` be presentations of the unnormalized and
normalized operators with witnesses `ds`, for a parameter system `S` with entire `ε`-factors and
pair `L`-factors regular in the right half-plane cut out by the exponents. For every Haar
measure `μ` there are a normalized presentation `P` with the same witnesses and `P₀`, a real
`c₀` and `κ > 0` with `μ = κ ·` (the self-dual measure of `ψ_a`), such that whenever
`c₀ < Re(s 0 - s 1)` the denominator of `P` does not vanish at `s` and every intertwining
integral `A` for `μ` at `s` satisfies, on every `f`,

`(L-denominator(s) · P.den s) • (open-cell form of A) f =
  (κ ^ #inversion coordinates · L-numerator(s)) • openCellNumerator P s f`. -/
theorem exists_openCellIntertwining_eq_num_regular (S : ParameterSystem K)
    (hε : ∀ a xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hL : ∀ xs ys z, (∀ x ∈ xs, ∀ y ∈ ys, 0 < z.re + S.exponentRe x + S.exponentRe y) →
      (S.pairL xs ys).denominator z ≠ 0)
    (a : Kˣ) {π : Blocks K (blockShape r t)} {ds : Fin (blockShape r t).length → List S.Param}
    {P₀ P' : MeromorphicFamily (B' := permutedShape (blockShape r t) swapBlocks) π
      (permutedBlocks (B := blockShape r t) swapBlocks π) id
      (permutedParameter (B := blockShape r t) swapBlocks)}
    (h : IsNormalizedPresentationWith S a (B := blockShape r t) swapBlocks π ds P₀ P')
    (μ : AdditiveHaarMeasure K) :
    ∃ (P : MeromorphicFamily (B' := permutedShape (blockShape r t) swapBlocks) π
        (permutedBlocks (B := blockShape r t) swapBlocks π) id
        (permutedParameter (B := blockShape r t) swapBlocks)) (c₀ : ℝ) (κ : ℝ≥0),
      IsNormalizedPresentationWith S a (B := blockShape r t) swapBlocks π ds P₀ P ∧
      0 < κ ∧ μ.measure = κ • (S.selfDualMeasure a).measure ∧
      ∀ s : Fin (blockShape r t).length → ℂ, c₀ < (s (0 : Fin 2) - s (1 : Fin 2)).re →
        P.IsRegularAt s ∧
        ∀ A : InducedMap (B := blockShape r t) (B' := permutedShape (blockShape r t) swapBlocks)
            π s (permutedBlocks (B := blockShape r t) swapBlocks π)
            (permutedParameter (B := blockShape r t) swapBlocks s),
          IsIntertwiningIntegral (B := blockShape r t) μ swapBlocks π s A →
          ∀ f : inducedKFinite π s,
            (normalizingDenominator S swapBlocks ds a s * P.den s) • openCellIntertwining A f =
              (((κ : ℝ) : ℂ) ^ Fintype.card (InversionCoordinates (blockShape r t) swapBlocks) *
                  normalizingNumerator S swapBlocks ds s) • openCellNumerator P s f := by
  have hex := exists_regular_normalizedPresentationWith hε hL h
  obtain ⟨P, c, hP, hreg⟩ := hex
  have hcell := exists_openCellIntertwining_eq_num S a hP μ
  obtain ⟨c₀, κ, hκ, hμ, hA⟩ := hcell
  refine ⟨P, max c₀ c, κ, hP, hκ, hμ, fun s hs =>
    ⟨hreg s fun ij hij => ?_, hA s (lt_of_le_of_lt (le_max_left _ _) hs)⟩⟩
  have hset : permutationInversions 2 (Equiv.swap (0 : Fin 2) 1) =
      {((0 : Fin 2), (1 : Fin 2))} :=
    permutationInversions_swap_adjacent rfl
  have hij' : ij ∈ ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)) := by
    rw [← hset]
    exact hij
  have h01 : ij = ((0 : Fin 2), (1 : Fin 2)) := Finset.mem_singleton.mp hij'
  rw [h01]
  exact lt_of_le_of_lt (le_max_right _ _) hs

end BlockSwap

end Langlands.NormalizedIntertwining.Archimedean
