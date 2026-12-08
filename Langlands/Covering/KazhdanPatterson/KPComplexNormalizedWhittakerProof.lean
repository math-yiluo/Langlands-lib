import Langlands.Covering.KazhdanPatterson.KPExceptionalFlatConstantTermHolomorphyReduction
import Langlands.Covering.KazhdanPatterson.KPComplexNormalizedWhittakerStatement
import Langlands.Covering.KazhdanPatterson.KPComplexOpenCellJacquet
import Langlands.Analysis.Meromorphic.IdentityTheorem
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-!
# The normalized Whittaker functional over `ℂ` does not vanish: proof

This module proves `KPComplexNormalizedWhittakerStatement`. For `s₀` in the closed dominant region,
the flat family `F` is a member of the open-cell family of
`Langlands.Covering.KazhdanPatterson.KPComplexOpenCellSection` whose Jacquet integral `J` is entire
and does not vanish at `s₀` (`exists_jacquetIntegral_ne_zero`). Every meromorphic continuation
`s ↦ Λ s (F s)` agrees with `J` on its domain of holomorphy, by the identity theorem: both are
meromorphic, and they agree on the nonempty open set of dominant points of the domain given by the
continuation. The normalizing factor is continuous and nonzero at `s₀`, since all the Gamma
functions in it are evaluated at points of positive real part. Hence the normalized functional
tends to `c = factor(s₀) · J(s₀) ≠ 0`.
-/

noncomputable section

open Filter Topology
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Analysis.Meromorphic KPComplexOpenCell

/-! ## The normalizing factor -/

theorem Gammaℂ_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.Gammaℂ z ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  have h2π : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero_of_re_pos hz)
  intro h
  rw [Complex.cpow_eq_zero_iff] at h
  exact h2π h.1

theorem differentiableAt_Gammaℂ_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.Gammaℂ z := by
  have hG : DifferentiableAt ℂ Complex.Gamma z := by
    refine Complex.differentiableAt_Gamma z fun m hm => ?_
    have h := congrArg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at h
    have := Nat.cast_nonneg (α := ℝ) m
    linarith
  have h2π : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hfun : Complex.Gammaℂ = fun s => 2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s :=
    funext Complex.Gammaℂ_def
  rw [hfun]
  refine DifferentiableAt.mul (DifferentiableAt.const_mul ?_ 2) hG
  refine DifferentiableAt.const_cpow ?_ (Or.inl h2π)
  fun_prop

theorem kpComplexLFactor_ne_zero {d : ℤ} {a : ℂ} (h : 0 < (a + (d.natAbs : ℂ) / 2).re) :
    kpComplexLFactor d a ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (Gammaℂ_ne_zero_of_re_pos h)

theorem continuousAt_kpComplexLFactor {r : ℕ} (d : ℤ) {f : (Fin r → ℂ) → ℂ} {s₀ : Fin r → ℂ}
    (hf : ContinuousAt f s₀) (h : 0 < (f s₀ + (d.natAbs : ℂ) / 2).re) :
    ContinuousAt (fun s => kpComplexLFactor d (f s)) s₀ := by
  unfold kpComplexLFactor
  refine continuousAt_const.mul ?_
  exact ContinuousAt.comp (g := Complex.Gammaℂ) (f := fun s => f s + (d.natAbs : ℂ) / 2)
    (differentiableAt_Gammaℂ_of_re_pos h).continuousAt (hf.add continuousAt_const)

theorem continuousAt_finset_prod' {ι : Type*} {r : ℕ} (P : Finset ι)
    {g : ι → (Fin r → ℂ) → ℂ} {s₀ : Fin r → ℂ} (h : ∀ p ∈ P, ContinuousAt (g p) s₀) :
    ContinuousAt (fun s => ∏ p ∈ P, g p s) s₀ :=
  tendsto_finsetProd P h

/-- At a point `s₀` of the closed dominant region, the normalizing factor is continuous and
nonzero: the Gamma functions of `Γ^n_ℂ` are evaluated at points of real part at least `1/n`, and
those of the `L`-product at points of real part at least `1`. -/
theorem continuousAt_kpComplexNormalizedWhittakerFactor {n : ℕ} (hn : 0 < n) {r : ℕ}
    (k : Fin r → ℤ) {s₀ : Fin r → ℂ} (hs₀ : s₀ ∈ kpComplexClosedDominantRegion r) :
    ContinuousAt (kpComplexNormalizedWhittakerFactor n k) s₀ ∧
      kpComplexNormalizedWhittakerFactor n k s₀ ≠ 0 := by
  set P := (Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.1 < p.2)
  have hP : ∀ p ∈ P, 0 ≤ (s₀ p.1 - s₀ p.2).re := fun p hp =>
    hs₀ p.1 p.2 (Finset.mem_filter.mp hp).2
  have hΓre : ∀ p ∈ P, ∀ j ∈ Finset.Ico 1 n,
      0 < (s₀ p.1 - s₀ p.2 + (j : ℂ) / (n : ℂ) + ((k p.1 - k p.2).natAbs : ℂ) / 2).re := by
    intro p hp j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have e : s₀ p.1 - s₀ p.2 + (j : ℂ) / (n : ℂ) + ((k p.1 - k p.2).natAbs : ℂ) / 2 =
        (s₀ p.1 - s₀ p.2) + (((j : ℝ) / n + ((k p.1 - k p.2).natAbs : ℝ) / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, Complex.add_re, Complex.ofReal_re]
    have h1 : 0 < (j : ℝ) / n :=
      div_pos (by exact_mod_cast Nat.lt_of_lt_of_le zero_lt_one hj1) (by exact_mod_cast hn)
    have h2 : 0 ≤ ((k p.1 - k p.2).natAbs : ℝ) / 2 := by positivity
    linarith [hP p hp]
  have hLre : ∀ p ∈ P, 0 < (1 + (n : ℂ) * (s₀ p.1 - s₀ p.2) +
      (((n : ℤ) * (k p.1 - k p.2)).natAbs : ℂ) / 2).re := by
    intro p hp
    have e : 1 + (n : ℂ) * (s₀ p.1 - s₀ p.2) + (((n : ℤ) * (k p.1 - k p.2)).natAbs : ℂ) / 2 =
        ((n : ℝ) : ℂ) * (s₀ p.1 - s₀ p.2) +
          ((1 + (((n : ℤ) * (k p.1 - k p.2)).natAbs : ℝ) / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
    have h1 : 0 ≤ (n : ℝ) * (s₀ p.1 - s₀ p.2).re := mul_nonneg (Nat.cast_nonneg n) (hP p hp)
    have h2 : 0 ≤ (((n : ℤ) * (k p.1 - k p.2)).natAbs : ℝ) / 2 := by positivity
    linarith
  have hΓc : ContinuousAt (kpComplexMetaplecticGammaFactor n k) s₀ := by
    unfold kpComplexMetaplecticGammaFactor
    refine continuousAt_finset_prod' P fun p hp => continuousAt_finset_prod' _ fun j hj => ?_
    exact continuousAt_kpComplexLFactor _ (by fun_prop) (hΓre p hp j hj)
  have hΓne : kpComplexMetaplecticGammaFactor n k s₀ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => Finset.prod_ne_zero_iff.mpr fun j hj =>
      kpComplexLFactor_ne_zero (hΓre p hp j hj)
  have hLc : ContinuousAt (kpComplexMetaplecticLProduct n k) s₀ := by
    unfold kpComplexMetaplecticLProduct
    refine continuousAt_finset_prod' P fun p hp => ?_
    exact continuousAt_kpComplexLFactor _ (by fun_prop) (hLre p hp)
  have hLne : kpComplexMetaplecticLProduct n k s₀ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => kpComplexLFactor_ne_zero (hLre p hp)
  refine ⟨?_, mul_ne_zero (inv_ne_zero hΓne) hLne⟩
  show ContinuousAt (fun s => (kpComplexMetaplecticGammaFactor n k s)⁻¹ *
    kpComplexMetaplecticLProduct n k s) s₀
  exact (hΓc.inv₀ hΓne).mul hLc

/-! ## The dominant region and the identity theorem -/

theorem isOpen_kpComplexDominantRegion (r : ℕ) : IsOpen (kpComplexDominantRegion r) := by
  have h : kpComplexDominantRegion r =
      ⋂ i : Fin r, ⋂ j : Fin r, {s : Fin r → ℂ | i < j → 0 < (s i - s j).re} := by
    ext s
    simp [kpComplexDominantRegion]
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i < j
  · simp only [hij, true_implies]
    exact isOpen_lt continuous_const
      (Complex.continuous_re.comp ((continuous_apply i).sub (continuous_apply j)))
  · simp only [hij, false_implies, Set.ofPred_true]
    exact isOpen_univ

theorem kpComplexDominantRegion_nonempty (r : ℕ) : (kpComplexDominantRegion r).Nonempty := by
  refine ⟨fun i => -(((i : ℕ) : ℝ) : ℂ), fun i j hij => ?_⟩
  simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
  have : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast hij
  linarith

/-! ## The assertion -/

/-- Kazhdan–Patterson's assertion in the proof of Corollary II.2.4 (printed p. 122), over `ℂ`. -/
theorem kpComplexNormalizedWhittaker : KPComplexNormalizedWhittakerStatement := by
  intro n hn r k Λ hΛ s₀ hs₀
  obtain ⟨ε, φ, hε, hφ, hJd, hJ0⟩ := exists_jacquetIntegral_ne_zero k s₀
  have hF := isKPComplexFlatFamily_openCellSection k hε hφ
  obtain ⟨hfc, hf0⟩ := continuousAt_kpComplexNormalizedWhittakerFactor hn k hs₀
  refine ⟨openCellSection k ε φ, hF, kpComplexNormalizedWhittakerFactor n k s₀ *
    kpComplexCoordinateJacquetIntegral (openCellSection k ε φ s₀), mul_ne_zero hf0 hJ0,
    fun U hU => ?_⟩
  obtain ⟨U₀, hU₀, hEq⟩ := hΛ (openCellSection k ε φ) hF
  have hJm := isMeromorphicOn_univ_of_differentiable hJd
  have hU₀o : IsOpen U₀ := (isMeromorphicOn_iff.1 hU₀).1
  have hU₀d : Dense U₀ := (isMeromorphicOn_iff.1 hU₀).2.1
  have hVne : (kpComplexDominantRegion r ∩ U₀).Nonempty :=
    hU₀d.inter_open_nonempty _ (isOpen_kpComplexDominantRegion r)
      (kpComplexDominantRegion_nonempty r)
  have hid := hU.eq_of_eqOn_isOpen hJm ((isOpen_kpComplexDominantRegion r).inter hU₀o) hVne
    fun s hs _ _ => hEq s hs.2 hs.1
  have hcont : ContinuousAt (fun s => kpComplexNormalizedWhittakerFactor n k s *
      kpComplexCoordinateJacquetIntegral (openCellSection k ε φ s)) s₀ :=
    hfc.mul hJd.continuous.continuousAt
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [hid s hs (Set.mem_univ s)]

end Langlands.KazhdanPatterson
