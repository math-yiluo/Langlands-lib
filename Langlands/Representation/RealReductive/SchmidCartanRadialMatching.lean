import Langlands.Representation.RealReductive.SchmidCartanNormalDerivative
import Langlands.Representation.Archimedean.RankOneWallDensity

/-! # The Schmid numerator from a weak rank-one equation -/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions
open Langlands.Archimedean Langlands.HarmonicAnalysis
open Classical

namespace Langlands.RealReductive

variable {W Z : Type*} [Fintype W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  (rate : W → ℝ) (weight : W → Z →ₗ[ℝ] ℂ)

/-- The normalized exponential formula along a ray in the complex normal line.
The reciprocal factor accounts for the linear factor of the denominator. -/
def schmidCartanWallFormula (coeff : W → ℂ) (m : Z × ℝ → ℂ) (s : ℝ) (u : ℂ)
    (x : Z × ℝ) : ℂ :=
  m (x.1, s * x.2 ^ 2) * ∑ w, (u⁻¹ * coeff w) *
    Complex.exp (weight w x.1 + u * (rate w * x.2 : ℝ))

variable [FiniteDimensional ℝ Z]

theorem contDiff_schmidCartanWallFormula (coeff : W → ℂ) {m : Z × ℝ → ℂ}
    (hm : ContDiff ℝ ∞ m) (s : ℝ) (u : ℂ) :
    ContDiff ℝ ∞ (schmidCartanWallFormula rate weight coeff m s u) := by
  refine (hm.comp (contDiff_fst.prodMk (contDiff_const.mul (contDiff_snd.pow 2)))).mul
    (ContDiff.sum fun w _ => contDiff_const.mul (ContDiff.cexp ?_))
  exact (((weight w).toContinuousLinearMap.contDiff).comp contDiff_fst).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)))

omit [FiniteDimensional ℝ Z] in
theorem rankOneWallDerivative_schmidCartanWallFormula (coeff : W → ℂ) {m : Z × ℝ → ℂ}
    (hm : ContDiff ℝ ∞ m) (s : ℝ) {u : ℂ} (hu : u ≠ 0) (z : Z) :
    rankOneWallDerivative (schmidCartanWallFormula rate weight coeff m s u) z =
      m (z,0) * schmidCartanNormalDerivative rate weight coeff z := by
  have hq : HasDerivAt (fun t : ℝ => s * t ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul s
  have hm' : HasDerivAt (fun t : ℝ => m (z, s * t ^ 2)) 0 0 := by
    simpa [show ((0 : Z), (0 : ℝ)) = 0 by rfl] using! ((hm.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const _ z).prodMk hq))
  let F (t : ℝ) := ∑ w, (u⁻¹ * coeff w) * Complex.exp (weight w z + u * (rate w * t : ℝ))
  have hf : HasDerivAt F (schmidCartanNormalDerivative rate weight coeff z) 0 := by
    rw [schmidCartanNormalDerivative_eq_wallExpansion]
    unfold F schmidCartanWallExpansion
    apply HasDerivAt.fun_sum
    intro w _
    have he := (((((hasDerivAt_id' (0 : ℝ)).const_mul (rate w)).ofReal_comp.const_mul u).const_add
      (weight w z)).cexp.const_mul (u⁻¹ * coeff w))
    simp only [mul_zero, Complex.ofReal_zero, add_zero, mul_one] at he
    convert he using 1
    field_simp
  simpa only [zero_mul, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] using! (hm'.mul hf).deriv

variable [MeasurableSpace Z] [BorelSpace Z] (μ : Measure Z) [IsLocallyFiniteMeasure μ]
  [μ.IsOpenPosMeasure] {U : Opens Z} {V : Opens ℝ}

local notation "Tests" => 𝓓(productTestDomain U V, ℝ)

/-- The weak radial equation identifies the normal derivatives of the split and
compact exponential expansions once the common nonvanishing factor is removed. -/
theorem schmidCartanNormalDerivative_eqOn_of_radial
    (C : LinearMap.BilinForm ℝ Z) (hC : C.Nondegenerate)
    {k : ℝ} (hk : k ≠ 0) (ev : ℂ) (S : 𝓓'(productTestDomain U V, ℂ))
    (hS : ∀ f : Tests, S (k • rankOneRadialTransposeTest f + rankOneCentralLaplacianTest C hC f) =
      ev * S f) (hV : (0 : ℝ) ∈ V) {m : Z × ℝ → ℂ} (hm : ContDiff ℝ ∞ m)
    (hm0 : ∀ z ∈ U, m (z,0) ≠ 0) {u : ℂ} (hu : u ≠ 0) (a b : W → ℂ)
    (hs : ∀ f : Tests, tsupport f ⊆ {x : Z × ℝ | x.2 ≠ 0} →
      S f = ∫ x, (f x : ℂ) * rankOneWallDensity
        (schmidCartanWallFormula rate weight a m 1 1)
        (schmidCartanWallFormula rate weight b m (-1) u) x ∂μ.prod volume) :
    EqOn (schmidCartanNormalDerivative rate weight a)
      (schmidCartanNormalDerivative rate weight b) U := by
  intro z hz
  have he := rankOneWallDerivative_eqOn_of_integral μ C hC hk ev S hS hV
    (contDiff_schmidCartanWallFormula rate weight a hm 1 1)
    (contDiff_schmidCartanWallFormula rate weight b hm (-1) u) hs hz
  rw [rankOneWallDerivative_schmidCartanWallFormula _ _ _ hm _ one_ne_zero,
      rankOneWallDerivative_schmidCartanWallFormula _ _ _ hm _ hu] at he
  exact mul_left_cancel₀ (hm0 z hz) he

/-- The split Schmid numerator from an off-wall exponential formula,
the weak eigen-equation, reflected weight data and a growth bound. -/
theorem schmidSplitCartanExpansion_eq_numerator_of_radial
    {E : Type*} (weyl : Finset W) (positive : Finset E) (root : W → E) (sign : W → ℂ)
    (s : Equiv.Perm W) (hs : Function.Involutive s) (coeff : W → ℂ)
    (hsrate : ∀ w, rate (s w) = -rate w) (hregular : ∀ w, rate w ≠ 0)
    (hside : ∀ w ∈ weyl, root w ∈ positive ↔ rate w < 0)
    (hpair : ∀ j k, weight k = weight j ↔ k = j ∨ k = s j)
    (hne : (U : Set Z).Nonempty) (hV : (0 : ℝ) ∈ V)
    (C : LinearMap.BilinForm ℝ Z) (hC : C.Nondegenerate)
    {k : ℝ} (hk : k ≠ 0) (ev : ℂ) (S : 𝓓'(productTestDomain U V, ℂ))
    (hS : ∀ f : Tests, S (k • rankOneRadialTransposeTest f + rankOneCentralLaplacianTest C hC f) =
      ev * S f) {m : Z × ℝ → ℂ} (hm : ContDiff ℝ ∞ m)
    (hm0 : ∀ z ∈ U, m (z,0) ≠ 0) {u : ℂ} (hu : u ≠ 0)
    (hreg : ∀ f : Tests, tsupport f ⊆ {x : Z × ℝ | x.2 ≠ 0} →
      S f = ∫ x, (f x : ℂ) * rankOneWallDensity
        (schmidCartanWallFormula rate weight coeff m 1 1)
        (schmidCartanWallFormula rate weight (fun w => if w ∈ weyl then sign w else 0)
          m (-1) u) x ∂μ.prod volume)
    (hgrowth : ∀ x : (U : Set Z), ∃ (M : ℝ) (n : ℕ), ∀ᶠ t : ℝ in atTop,
      ‖schmidSplitCartanExpansion rate (fun w (y : (U : Set Z)) => weight w y) coeff x t‖ ≤ M * t ^ n)
    (x : (U : Set Z)) (t : ℝ) :
    schmidSplitCartanExpansion rate (fun w (y : (U : Set Z)) => weight w y) coeff x t =
      schmidSplitCartanNumerator weyl positive root sign
        (fun w => weight w x + (rate w * t : ℝ))
        (fun w => weight (s w) x + (rate (s w) * t : ℝ)) := by
  exact schmidSplitCartanExpansion_eq_numerator_of_normalDerivative weyl positive root sign s hs
    rate weight coeff hsrate hregular hside hpair U.isOpen hne
    (schmidCartanNormalDerivative_eqOn_of_radial rate weight μ C hC hk ev S hS hV
      hm hm0 hu coeff _ hreg) hgrowth x t

end Langlands.RealReductive
