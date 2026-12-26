import Langlands.Endoscopy.CoTempered.MixedPairFactorRatio
import Langlands.Representation.NormalizedIntertwining.PresentationCalculus
import Langlands.Representation.NormalizedIntertwining.PresentationComparison
import Langlands.Representation.NormalizedIntertwining.PresentationChamberUniqueness
import Langlands.Representation.NormalizedIntertwining.CocycleRegular
import Langlands.Representation.NormalizedIntertwining.RegularEvalAnalytic

/-! # The change of normalization from `(hat, low)` to `(hat, tgt₀)` on `hat × low` -/

noncomputable section

namespace Langlands.Endoscopy.CoTempered

open GeneralLinear HarmonicAnalysis Plancherel NormalizedIntertwining
open Langlands.Endoscopy.LocalFactor
open Filter _root_.Topology _root_.Polynomial

universe u t l v

namespace MixedPairRenormalization

/-! ### A divisibility forced by a finite limit -/

/-- Suppose `PB ≠ 0` and `f · PB(u) = r · PA(u)` on a punctured neighbourhood of `0`
wherever `PB(u) ≠ 0`. If `u` tends to `1` avoiding `1`, `f` has a finite limit and `r`
has a nonzero limit, then `(X - C 1) ^ rootMultiplicity 1 PB ∣ PA`. For `PA ≠ 0` this
is equivalent to `rootMultiplicity 1 PB ≤ rootMultiplicity 1 PA`. -/
theorem pow_rootMultiplicity_dvd_of_tendsto {u f r : ℂ → ℂ} {PA PB : ℂ[X]} {ℓ r₀ : ℂ}
    (hPB : PB ≠ 0) (hu : Tendsto u (𝓝[≠] 0) (𝓝[≠] 1)) (hf : Tendsto f (𝓝[≠] 0) (𝓝 ℓ))
    (hr : Tendsto r (𝓝[≠] 0) (𝓝 r₀)) (hr₀ : r₀ ≠ 0)
    (h : ∀ᶠ z in 𝓝[≠] 0, PB.eval (u z) ≠ 0 → f z * PB.eval (u z) = r z * PA.eval (u z)) :
    (X - C 1) ^ rootMultiplicity 1 PB ∣ PA := by
  by_cases hPA : PA = 0
  · rw [hPA]
    exact dvd_zero _
  rw [← le_rootMultiplicity_iff hPA]
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨QB, hQB1, hPBe⟩ : ∃ QB : ℂ[X], QB.eval 1 ≠ 0 ∧
      (X - C 1) ^ rootMultiplicity 1 PB * QB = PB :=
    ⟨_, eval_divByMonic_pow_rootMultiplicity_ne_zero 1 hPB,
      pow_mul_divByMonic_rootMultiplicity_eq PB 1⟩
  obtain ⟨QA, hQA1, hPAe⟩ : ∃ QA : ℂ[X], QA.eval 1 ≠ 0 ∧
      (X - C 1) ^ rootMultiplicity 1 PA * QA = PA :=
    ⟨_, eval_divByMonic_pow_rootMultiplicity_ne_zero 1 hPA,
      pow_mul_divByMonic_rootMultiplicity_eq PA 1⟩
  have hu' : Tendsto u (𝓝[≠] 0) (𝓝 1) := hu.mono_right nhdsWithin_le_nhds
  have hu1 : ∀ᶠ z in 𝓝[≠] 0, u z ≠ 1 := hu.eventually self_mem_nhdsWithin
  have hQBt : Tendsto (fun z => QB.eval (u z)) (𝓝[≠] 0) (𝓝 (QB.eval 1)) :=
    (QB.continuous.tendsto 1).comp hu'
  have hQAt : Tendsto (fun z => QA.eval (u z)) (𝓝[≠] 0) (𝓝 (QA.eval 1)) :=
    (QA.continuous.tendsto 1).comp hu'
  have hQBne : ∀ᶠ z in 𝓝[≠] 0, QB.eval (u z) ≠ 0 := hQBt.eventually_ne hQB1
  have heq : ∀ᶠ z in 𝓝[≠] 0,
      f z * (u z - 1) ^ (rootMultiplicity 1 PB - rootMultiplicity 1 PA) * QB.eval (u z) =
        r z * QA.eval (u z) := by
    filter_upwards [h, hu1, hQBne] with z hz hz1 hzB
    have hsub : u z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hPBz : PB.eval (u z) = (u z - 1) ^ rootMultiplicity 1 PB * QB.eval (u z) := by
      have h0 := congrArg (eval (u z)) hPBe
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h0
      exact h0.symm
    have hPAz : PA.eval (u z) = (u z - 1) ^ rootMultiplicity 1 PA * QA.eval (u z) := by
      have h0 := congrArg (eval (u z)) hPAe
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h0
      exact h0.symm
    have hne : PB.eval (u z) ≠ 0 := by
      rw [hPBz]
      exact mul_ne_zero (pow_ne_zero _ hsub) hzB
    have h1 := hz hne
    rw [hPBz, hPAz] at h1
    have hkj : rootMultiplicity 1 PB =
        rootMultiplicity 1 PA + (rootMultiplicity 1 PB - rootMultiplicity 1 PA) :=
      (Nat.add_sub_cancel' hlt.le).symm
    rw [hkj, pow_add] at h1
    apply mul_left_cancel₀ (pow_ne_zero (rootMultiplicity 1 PA) hsub)
    linear_combination h1
  have hL : Tendsto
      (fun z => f z * (u z - 1) ^ (rootMultiplicity 1 PB - rootMultiplicity 1 PA) *
        QB.eval (u z)) (𝓝[≠] 0)
      (𝓝 (ℓ * (1 - 1) ^ (rootMultiplicity 1 PB - rootMultiplicity 1 PA) * QB.eval 1)) :=
    (hf.mul ((hu'.sub_const 1).pow _)).mul hQBt
  have hR : Tendsto (fun z => r z * QA.eval (u z)) (𝓝[≠] 0) (𝓝 (r₀ * QA.eval 1)) :=
    hr.mul hQAt
  have hlim := tendsto_nhds_unique (hL.congr' heq) hR
  rw [sub_self, zero_pow (Nat.sub_ne_zero_of_lt hlt), mul_zero, zero_mul] at hlim
  exact mul_ne_zero hr₀ hQA1 hlim.symm

/-- The spectral point `q^{-z}` tends to `1` avoiding `1` as `z` tends to `0` avoiding `0`. -/
theorem tendsto_spectralPoint {q : ℕ} (hq : 1 < q) :
    Tendsto (fun z => RankinSelberg.spectralPoint q z) (𝓝[≠] 0) (𝓝[≠] 1) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hd : HasDerivAt (fun z : ℂ => (q : ℂ) ^ (-z))
      ((q : ℂ) ^ (-(0 : ℂ)) * Complex.log q * (-1)) 0 :=
    (hasDerivAt_id' (0 : ℂ)).neg.const_cpow (Or.inl hq0)
  have hlog : Complex.log q ≠ 0 := by
    intro h0
    have h1 := Complex.exp_log hq0
    rw [h0, Complex.exp_zero] at h1
    have h2 : (q : ℂ) = ((1 : ℕ) : ℂ) := by rw [← h1, Nat.cast_one]
    have h3 : q = 1 := by exact_mod_cast h2
    omega
  have hlim := hd.tendsto_nhdsNE (by simp [hlog])
  simpa [RankinSelberg.spectralPoint] using hlim

/-! ### The two-block normalizing factors -/

section Ratio

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)

theorem permutationInversions_swap :
    permutationInversions 2 (Equiv.swap (0 : Fin 2) (1 : Fin 2)) =
      {((0 : Fin 2), (1 : Fin 2))} := by
  decide

theorem normalizingNumerator_swap (L : Fin 2 → Fin 2 → ℂ[X]) (s : Fin 2 → ℂ) :
    normalizingNumerator T (Equiv.swap (0 : Fin 2) (1 : Fin 2)) L s =
      (L 0 1).eval (RankinSelberg.spectralPoint T.residueCardinality 1 *
        RankinSelberg.spectralPoint T.residueCardinality (s 0 - s 1)) := by
  rw [normalizingNumerator, permutationInversions_swap, Finset.prod_singleton,
    ← spectralPoint_add, add_sub_assoc]

theorem normalizingDenominator_swap (L : Fin 2 → Fin 2 → ℂ[X]) (e : Fin 2 → Fin 2 → ℂˣ × ℤ)
    (s : Fin 2 → ℂ) :
    normalizingDenominator T (Equiv.swap (0 : Fin 2) (1 : Fin 2)) L e s =
      (L 0 1).eval (RankinSelberg.spectralPoint T.residueCardinality (s 0 - s 1)) *
        (((e 0 1).1 : ℂ) *
          RankinSelberg.spectralPoint T.residueCardinality (s 0 - s 1) ^ (e 0 1).2) := by
  rw [normalizingDenominator, permutationInversions_swap, Finset.prod_singleton,
    RankinSelberg.epsilonMonomial]

/-- The regular function `c · χ(x^n) · Q(χ(x))` for `x` the pair uniformizer of the two
coordinates. -/
def pairRegular (c : ℂ) (n : ℤ) (Q : ℂ[X]) : RegularFunction T (Fin 2) :=
  algebraMap ℂ (RegularFunction T (Fin 2)) c * evalRegular T (pairUniformizer T 0 1 ^ n) *
    aeval (evalRegular T (pairUniformizer T 0 1)) Q

theorem regularEval_pairRegular (c : ℂ) (n : ℤ) (Q : ℂ[X]) (s : Fin 2 → ℂ) :
    regularEval T (pairRegular T c n Q) s =
      c * RankinSelberg.spectralPoint T.residueCardinality (s 0 - s 1) ^ n *
        Q.eval (RankinSelberg.spectralPoint T.residueCardinality (s 0 - s 1)) := by
  rw [pairRegular, regularEval_mul, regularEval_mul, regularEval_algebraMap,
    regularEval_evalRegular_zpow, regularEval_pairUniformizer, regularEval_aeval,
    regularEval_pairUniformizer]

theorem analyticAt_line : AnalyticAt ℂ (fun z : ℂ => (![z, 0] : Fin 2 → ℂ)) 0 := by
  have hfun : (fun z : ℂ => (![z, 0] : Fin 2 → ℂ)) =
      ⇑((ContinuousLinearMap.id ℂ ℂ).smulRight (![1, 0] : Fin 2 → ℂ)) := by
    funext z
    ext i
    fin_cases i <;> simp
  rw [hfun]
  exact ContinuousLinearMap.analyticAt _ _

/-- Regular functions `a`, `b` with `a · (N' D) = b · (N D')`, `b` nonzero on the diagonal
and `a = c₀ b` there, when `N D' / (D N')` along `(z, 0)` extends to `0` with value `c₀`. -/
theorem exists_regular_ratio (L L' : Fin 2 → Fin 2 → ℂ[X]) (e e' : Fin 2 → Fin 2 → ℂˣ × ℤ)
    (hL : L 0 1 ≠ 0) (hL' : L' 0 1 ≠ 0) (f : ℂ → ℂ)
    (hf : ∀ z, f z = normalizingNumerator T (Equiv.swap (0 : Fin 2) (1 : Fin 2)) L ![z, 0] *
        normalizingDenominator T (Equiv.swap (0 : Fin 2) (1 : Fin 2)) L' e' ![z, 0] /
      (normalizingDenominator T (Equiv.swap (0 : Fin 2) (1 : Fin 2)) L e ![z, 0] *
        normalizingNumerator T (Equiv.swap (0 : Fin 2) (1 : Fin 2)) L' ![z, 0]))
    {c₀ : ℂ} (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = c₀) (hfg : f =ᶠ[𝓝[≠] 0] g) :
    ∃ a b : RegularFunction T (Fin 2),
      (∀ s, regularEval T a s *
          (normalizingNumerator T (Equiv.swap (0 : Fin 2) (1 : Fin 2)) L' s *
            normalizingDenominator T (Equiv.swap (0 : Fin 2) (1 : Fin 2)) L e s) =
        regularEval T b s *
          (normalizingNumerator T (Equiv.swap (0 : Fin 2) (1 : Fin 2)) L s *
            normalizingDenominator T (Equiv.swap (0 : Fin 2) (1 : Fin 2)) L' e' s)) ∧
      ∀ s₀ : Fin 2 → ℂ, s₀ 0 = s₀ 1 →
        regularEval T b s₀ ≠ 0 ∧ regularEval T a s₀ = c₀ * regularEval T b s₀ := by
  have hq : 1 < T.residueCardinality := T.residueCardinality_gt_one
  have hκ : RankinSelberg.spectralPoint T.residueCardinality 1 ≠ 0 :=
    RankinSelberg.spectralPoint_ne_zero hq 1
  have hsp0 : ∀ z, RankinSelberg.spectralPoint T.residueCardinality z ≠ 0 :=
    fun z => RankinSelberg.spectralPoint_ne_zero hq z
  have hline : ∀ z : ℂ, (![z, 0] : Fin 2 → ℂ) 0 - (![z, 0] : Fin 2 → ℂ) 1 = z := by
    intro z
    simp
  have hcomp : ∀ P : ℂ[X], P ≠ 0 →
      P.comp (C (RankinSelberg.spectralPoint T.residueCardinality 1) * X) ≠ 0 := by
    intro P hP h0
    have h1 := leadingCoeff_comp (p := P)
      (q := C (RankinSelberg.spectralPoint T.residueCardinality 1) * X)
      (by rw [natDegree_C_mul_X _ hκ]; exact one_ne_zero)
    rw [h0, leadingCoeff_zero, leadingCoeff_C_mul_X] at h1
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hP) (pow_ne_zero _ hκ) h1.symm
  obtain ⟨PA, hPA⟩ : ∃ PA : ℂ[X], PA =
      (L 0 1).comp (C (RankinSelberg.spectralPoint T.residueCardinality 1) * X) * L' 0 1 :=
    ⟨_, rfl⟩
  obtain ⟨PB, hPB⟩ : ∃ PB : ℂ[X], PB =
      (L' 0 1).comp (C (RankinSelberg.spectralPoint T.residueCardinality 1) * X) * L 0 1 :=
    ⟨_, rfl⟩
  have hPAe : ∀ x, PA.eval x =
      (L 0 1).eval (RankinSelberg.spectralPoint T.residueCardinality 1 * x) * (L' 0 1).eval x := by
    intro x
    rw [hPA, eval_mul, eval_comp, eval_mul, eval_C, eval_X]
  have hPBe : ∀ x, PB.eval x =
      (L' 0 1).eval (RankinSelberg.spectralPoint T.residueCardinality 1 * x) * (L 0 1).eval x := by
    intro x
    rw [hPB, eval_mul, eval_comp, eval_mul, eval_C, eval_X]
  have hPB0 : PB ≠ 0 := by
    rw [hPB]
    exact mul_ne_zero (hcomp _ hL') hL
  obtain ⟨QB, hQB1, hPBQ⟩ : ∃ QB : ℂ[X], QB.eval 1 ≠ 0 ∧
      (X - C 1) ^ rootMultiplicity 1 PB * QB = PB :=
    ⟨_, eval_divByMonic_pow_rootMultiplicity_ne_zero 1 hPB0,
      pow_mul_divByMonic_rootMultiplicity_eq PB 1⟩
  have hfz : ∀ z, f z =
      ((e' 0 1).1 * RankinSelberg.spectralPoint T.residueCardinality z ^ (e' 0 1).2 *
          PA.eval (RankinSelberg.spectralPoint T.residueCardinality z)) /
        ((e 0 1).1 * RankinSelberg.spectralPoint T.residueCardinality z ^ (e 0 1).2 *
          PB.eval (RankinSelberg.spectralPoint T.residueCardinality z)) := by
    intro z
    rw [hf z, normalizingNumerator_swap, normalizingNumerator_swap, normalizingDenominator_swap,
      normalizingDenominator_swap, hline, hPAe, hPBe]
    ring
  have hu := tendsto_spectralPoint hq
  have hu' : Tendsto (fun z => RankinSelberg.spectralPoint T.residueCardinality z) (𝓝[≠] 0)
      (𝓝 1) := hu.mono_right nhdsWithin_le_nhds
  have hflim : Tendsto f (𝓝[≠] 0) (𝓝 c₀) := by
    have h1 := (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hfg.symm
    rwa [hg0] at h1
  have hrlim : Tendsto
      (fun z => ((e' 0 1).1 * RankinSelberg.spectralPoint T.residueCardinality z ^ (e' 0 1).2) /
        ((e 0 1).1 * RankinSelberg.spectralPoint T.residueCardinality z ^ (e 0 1).2))
      (𝓝[≠] 0) (𝓝 (((e' 0 1).1 * 1 ^ (e' 0 1).2) / ((e 0 1).1 * 1 ^ (e 0 1).2))) :=
    (tendsto_const_nhds.mul (hu'.zpow₀ _ (Or.inl one_ne_zero))).div
      (tendsto_const_nhds.mul (hu'.zpow₀ _ (Or.inl one_ne_zero))) (by simp)
  have hdvd := pow_rootMultiplicity_dvd_of_tendsto (PA := PA) hPB0 hu hflim hrlim (by simp)
    (Eventually.of_forall fun z hz => by
      have hd1 : ((e 0 1).1 : ℂ) * RankinSelberg.spectralPoint T.residueCardinality z ^ (e 0 1).2 *
          PB.eval (RankinSelberg.spectralPoint T.residueCardinality z) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (Units.ne_zero _) (zpow_ne_zero _ (hsp0 z))) hz
      have hd2 : ((e 0 1).1 : ℂ) * RankinSelberg.spectralPoint T.residueCardinality z ^ (e 0 1).2
          ≠ 0 := mul_ne_zero (Units.ne_zero _) (zpow_ne_zero _ (hsp0 z))
      rw [hfz z, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hd1 hd2]
      ring)
  obtain ⟨R, hR⟩ := hdvd
  have hP : R * PB = QB * PA := by
    rw [hR]
    conv_lhs => rw [← hPBQ]
    ring
  have hpoly : ∀ x, R.eval x * PB.eval x = QB.eval x * PA.eval x := by
    intro x
    rw [← eval_mul, ← eval_mul, hP]
  refine ⟨pairRegular T (e' 0 1).1 (e' 0 1).2 R, pairRegular T (e 0 1).1 (e 0 1).2 QB, ?_, ?_⟩
  · intro s
    rw [regularEval_pairRegular, regularEval_pairRegular, normalizingNumerator_swap,
      normalizingNumerator_swap, normalizingDenominator_swap, normalizingDenominator_swap]
    have h1 := hpoly (RankinSelberg.spectralPoint T.residueCardinality (s 0 - s 1))
    rw [hPAe, hPBe] at h1
    linear_combination
      ((e' 0 1).1 * RankinSelberg.spectralPoint T.residueCardinality (s 0 - s 1) ^ (e' 0 1).2 *
        ((e 0 1).1 * RankinSelberg.spectralPoint T.residueCardinality (s 0 - s 1) ^ (e 0 1).2)) *
        h1
  -- values on the diagonal
  have hdiag : ∀ (c : ℂ) (n : ℤ) (Q : ℂ[X]) (s₀ : Fin 2 → ℂ), s₀ 0 = s₀ 1 →
      regularEval T (pairRegular T c n Q) s₀ = c * Q.eval 1 := by
    intro c n Q s₀ hs₀
    rw [regularEval_pairRegular, hs₀, sub_self]
    simp [RankinSelberg.spectralPoint]
  have hb00 : regularEval T (pairRegular T (e 0 1).1 (e 0 1).2 QB) ![0, 0] ≠ 0 := by
    rw [hdiag _ _ _ _ rfl]
    exact mul_ne_zero (Units.ne_zero _) hQB1
  -- the quotient of the regular functions along the line
  have hga : AnalyticAt ℂ (fun z : ℂ =>
      regularEval T (pairRegular T (e' 0 1).1 (e' 0 1).2 R) ![z, 0] /
        regularEval T (pairRegular T (e 0 1).1 (e 0 1).2 QB) ![z, 0]) 0 :=
    ((analyticOnNhd_regularEval T _ _ (Set.mem_univ _)).comp analyticAt_line).div
      ((analyticOnNhd_regularEval T _ _ (Set.mem_univ _)).comp analyticAt_line) hb00
  have hQBne : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      QB.eval (RankinSelberg.spectralPoint T.residueCardinality z) ≠ 0 :=
    ((QB.continuous.tendsto 1).comp hu').eventually_ne hQB1
  have hu1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), RankinSelberg.spectralPoint T.residueCardinality z ≠ 1 :=
    hu.eventually self_mem_nhdsWithin
  have hfa : f =ᶠ[𝓝[≠] 0] fun z : ℂ =>
      regularEval T (pairRegular T (e' 0 1).1 (e' 0 1).2 R) ![z, 0] /
        regularEval T (pairRegular T (e 0 1).1 (e 0 1).2 QB) ![z, 0] := by
    filter_upwards [hQBne, hu1] with z hzB hz1
    have hPBz : PB.eval (RankinSelberg.spectralPoint T.residueCardinality z) ≠ 0 := by
      rw [← hPBQ, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hz1)) hzB
    have hd1 : ((e 0 1).1 : ℂ) * RankinSelberg.spectralPoint T.residueCardinality z ^ (e 0 1).2 *
        PB.eval (RankinSelberg.spectralPoint T.residueCardinality z) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Units.ne_zero _) (zpow_ne_zero _ (hsp0 z))) hPBz
    have hd2 : ((e 0 1).1 : ℂ) * RankinSelberg.spectralPoint T.residueCardinality z ^ (e 0 1).2 *
        QB.eval (RankinSelberg.spectralPoint T.residueCardinality z) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Units.ne_zero _) (zpow_ne_zero _ (hsp0 z))) hzB
    rw [hfz z, regularEval_pairRegular, regularEval_pairRegular, hline,
      div_eq_div_iff hd1 hd2]
    have h1 := hpoly (RankinSelberg.spectralPoint T.residueCardinality z)
    linear_combination
      (-((e' 0 1).1 * RankinSelberg.spectralPoint T.residueCardinality z ^ (e' 0 1).2 *
        ((e 0 1).1 * RankinSelberg.spectralPoint T.residueCardinality z ^ (e 0 1).2))) * h1
  have hval : regularEval T (pairRegular T (e' 0 1).1 (e' 0 1).2 R) ![0, 0] /
      regularEval T (pairRegular T (e 0 1).1 (e 0 1).2 QB) ![0, 0] = c₀ :=
    ExtendsAtZero.unique ⟨_, hga, rfl, hfa⟩ ⟨g, hg, hg0, hfg⟩
  intro s₀ hs₀
  have hb := hdiag (e 0 1).1 (e 0 1).2 QB s₀ hs₀
  have ha := hdiag (e' 0 1).1 (e' 0 1).2 R s₀ hs₀
  rw [hdiag _ _ _ _ rfl, hdiag _ _ _ _ rfl] at hval
  rw [hdiag _ _ _ _ rfl] at hb00
  rw [ha, hb]
  refine ⟨hb00, ?_⟩
  rw [← hval]
  field_simp

end Ratio

/-! ### Rescaling a presentation -/

section Presentation

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ} {n : ℕ}

local notation "𝕋" => F.canonicalTopologicalData

/-- Write `r = N/D` and `r' = N'/D'` for the normalizing factors of `ρ` and `ρ'`.
If `a · N' · D = b · N · D'`, scaling the numerator of a presentation of
`r⁻¹ M(σ, π, ·)` by `a` and its denominator by `b` gives a presentation of
`(r')⁻¹ M(σ, π, ·)`. -/
theorem isReferenceNormalizedPresentation_scale {B : BlockShape n}
    {σ : Equiv.Perm (Fin B.length)} {π ρ ρ' : NormalizedIntertwining.Blocks.{u, max u v} 𝕋 B}
    {P P₀ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {L L' : Fin B.length → Fin B.length → ℂ[X]} {e e' : Fin B.length → Fin B.length → ℂˣ × ℤ}
    (hL : IsInversionPairFactors.{u, v} F ψ ν σ ρ L e)
    (hP₀ : IsSelfDualUnnormalizedPresentation F ψ ν σ π P₀)
    (hrel : ∀ s, (normalizingNumerator 𝕋 σ L s * P₀.denAt s) • P.num s =
      (P.denAt s * normalizingDenominator 𝕋 σ L e s) • P₀.num s)
    (hL' : IsInversionPairFactors.{u, v} F ψ ν σ ρ' L' e')
    (a b : RegularFunction 𝕋 (Fin B.length)) (hb : ∃ t, regularEval 𝕋 b t * P.denAt t ≠ 0)
    (hab : ∀ t, regularEval 𝕋 a t * (normalizingNumerator 𝕋 σ L' t *
        normalizingDenominator 𝕋 σ L e t) =
      regularEval 𝕋 b t * (normalizingNumerator 𝕋 σ L t * normalizingDenominator 𝕋 σ L' e' t)) :
    MixedOperators.IsReferenceNormalizedPresentation.{u, v} F ψ ν σ π ρ' (P.scale a b hb) := by
  refine ⟨L', e', P₀, hL', hP₀, ?_⟩
  obtain ⟨hopen, hdense⟩ := isOpen_dense_normalizingNumerator 𝕋 σ L hL.ne_zero
  refine RationalFamily.smul_num_eq_of_isOpen (P.scale a b hb) P₀
    (fun s => normalizingNumerator 𝕋 σ L' s * P₀.denAt s)
    (fun s => (P.scale a b hb).denAt s * normalizingDenominator 𝕋 σ L' e' s)
    ((analyticOnNhd_normalizingNumerator σ L').mul (analyticOnNhd_regularEval 𝕋 P₀.den))
    ((analyticOnNhd_regularEval 𝕋 (b * P.den)).mul (analyticOnNhd_normalizingDenominator σ L' e'))
    hopen hdense.nonempty ?_
  intro s hs
  have hs' : normalizingNumerator 𝕋 σ L s ≠ 0 := hs
  rw [RationalFamily.scale_num, RationalFamily.scale_denAt]
  apply smul_right_injective _ hs'
  dsimp only
  linear_combination (norm := module)
    (regularEval 𝕋 a s * normalizingNumerator 𝕋 σ L' s) • hrel s +
      (hab s) • (P.denAt s • P₀.num s)

/-- Scaling a presentation by regular functions `a`, `b` multiplies its value at `t` by `c`
when `b(t) ≠ 0` and `a(t) = c · b(t)`. -/
theorem value_scale_of_eq {T : F.TopologicalData} {N : ℕ} {B B' : BlockShape N} {ι : Type}
    [Fintype ι] {π : NormalizedIntertwining.Blocks.{u, v} T B}
    {π' : NormalizedIntertwining.Blocks.{u, v} T B'} {θ : (ι → ℂ) → Fin B.length → ℂ}
    {θ' : (ι → ℂ) → Fin B'.length → ℂ} (P : RationalFamily π π' θ θ')
    (a b : RegularFunction T ι) (hb : ∃ t, regularEval T b t * P.denAt t ≠ 0)
    {t : ι → ℂ} {c : ℂ} (hb0 : regularEval T b t ≠ 0)
    (hab : regularEval T a t = c * regularEval T b t) :
    (P.scale a b hb).value t = c • P.value t := by
  simp only [RationalFamily.value, RationalFamily.scale_denAt, RationalFamily.scale_num,
    smul_smul, hab]
  congr 1
  rw [mul_inv]
  calc (regularEval T b t)⁻¹ * (P.denAt t)⁻¹ * (c * regularEval T b t)
      = ((regularEval T b t)⁻¹ * regularEval T b t) * (c * (P.denAt t)⁻¹) := by ring
    _ = c * (P.denAt t)⁻¹ := by rw [inv_mul_cancel₀ hb0, one_mul]

end Presentation

end MixedPairRenormalization

open MixedPairRenormalization

/-- The comparison of the normalizing factors and the sign of the ratio of the normalizers
give the change of normalization from `(hat, low)` to `(hat, tgt₀)` on `hat × low`. -/
theorem mixedPairRenormalizationReduction :
    MixedPairRenormalizationReductionStatement.{u,t,l} := by
  intro hratio hsign p _ F E lift hbase ψ μ hsd m d X k ε hpar htemp hX hd σ hσ hc hσl ψW hψW ν c
    hfull hat low tgt₀ h₁ h₂ h c₀ hc₀ U hU
  obtain ⟨P, R, ⟨hsh, hπ, hs, A, ⟨Pf, ⟨L, e, P₀, hL, hP₀, hrel⟩, hreg, rfl⟩, rfl⟩, hUf⟩ := hU
  obtain ⟨L', e', hL', hfe⟩ := hratio lift hbase ψ μ hsd X k hpar htemp hX hd σ hσ hc hσl ψW hψW
    ν c hfull hat low tgt₀ h₁ h₂ h L e hL
  have hmem : ((0 : Fin 2), (1 : Fin 2)) ∈
      permutationInversions 2 (Equiv.swap (0 : Fin 2) (1 : Fin 2)) := by
    rw [permutationInversions_swap]
    exact Finset.mem_singleton_self _
  have hne : c₀ ≠ 0 := by
    rcases hsign lift hbase ψ μ hsd X k hpar htemp hX hd c₀ hc₀ with h0 | h0 <;> rw [h0] <;>
      norm_num
  obtain ⟨g, hg, hg0, hfg⟩ := hc₀
  obtain ⟨a, b, hab, hdiag⟩ := exists_regular_ratio _ L L' e e' (hL.ne_zero _ hmem)
    (hL'.ne_zero _ hmem) _ (fun z => rfl) g hg hg0 (hfe.trans hfg)
  obtain ⟨hb0, hab0⟩ := hdiag (TwistedGL.thetaParameter ![0, 0])
    (by simp [TwistedGL.thetaParameter])
  have hb : ∃ t, regularEval _ b t * Pf.denAt t ≠ 0 := ⟨_, mul_ne_zero hb0 hreg⟩
  refine ⟨U.trans (LinearEquiv.smulOfNeZero ℂ _ c₀ hne),
    ⟨P, _, ⟨hsh, hπ, hs, c₀ • Pf.value _, ⟨Pf.scale a b hb, ?_, ?_, ?_⟩, rfl⟩, ?_⟩, ?_⟩
  · exact isReferenceNormalizedPresentation_scale hL hP₀ hrel hL' a b hb hab
  · exact mul_ne_zero hb0 hreg
  · exact (value_scale_of_eq Pf a b hb hb0 hab0).symm
  · intro f
    refine (congrArg (fun x => c₀ • x) (hUf f)).trans ?_
    rw [← map_smul]
    congr 1
    exact (map_smul (inducedCast _ hsh hπ hs).toIntertwiningMap c₀
      (Pf.value _ (P.equiv.toLinearEquiv f))).symm
  · intro v
    rfl

end Langlands.Endoscopy.CoTempered
