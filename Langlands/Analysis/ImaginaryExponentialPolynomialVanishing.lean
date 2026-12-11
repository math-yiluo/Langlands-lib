import Langlands.Analysis.FaceExponentialPolynomialTail
import Langlands.Analysis.FaceRayCoefficientExtraction
import Langlands.Global.FiniteTranslationExponentPolynomials
import Mathlib.Algebra.MvPolynomial.Degrees

/-! # Vanishing of exponential polynomials on rays

Exponential polynomials `t ↦ ∑ᵢ pᵢ(t) e^{zᵢ t}` in a real variable `t`, with finitely many
purely imaginary exponents `zᵢ`, that tend to zero as `t → ∞` have zero polynomial coefficients
after grouping equal exponents. Combined with the tail bound of
`Langlands.Analysis.FaceExponentialPolynomialTail`, this gives the same conclusion for an
absolutely convergent series whose remaining exponents have real parts at most `-δ` and which
sums to zero on a half-line. The module also restricts multivariable polynomials to affine
lines with a degree bound and places multivariable polynomials in real coordinates in the
polynomial function spaces `Langlands.Global.polynomialFunctions`.
-/

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option autoImplicit false

namespace Langlands.Analysis

/-- A finite exponential polynomial with pairwise distinct purely imaginary exponents that tends
to zero at `+∞` has zero polynomial coefficients. -/
theorem eq_zero_of_tendsto_imaginaryExpPoly {ι : Type*} [Fintype ι] (z : ι → ℂ)
    (hz : Function.Injective z) (hre : ∀ i, (z i).re = 0) (p : ι → ℂ[X])
    (h : Tendsto (fun t : ℝ => ∑ i, (p i).eval (t : ℂ) * Complex.exp (z i * (t : ℂ)))
      atTop (𝓝 0)) :
    ∀ i, p i = 0 := by
  classical
  choose S w hw using fun j => faceRayCoefficientExtraction z hz hre j
  have hcoeff : ∀ d : ℕ, (∀ i, (p i).natDegree ≤ d) → ∀ j, (p j).coeff d = 0 := by
    intro d hd j
    have hlim := hw j d p (fun _ => 0)
      (fun t => -∑ i, (p i).eval (t : ℂ) * Complex.exp (z i * (t : ℂ))) hd
      (by simpa using h.neg) (Eventually.of_forall fun t => by simp)
    simp only [zero_div, mul_zero, Finset.sum_const_zero] at hlim
    exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm
  have key : ∀ n : ℕ, (∀ i, (p i).natDegree ≤ n) → ∀ i, p i = 0 := by
    intro n
    induction n with
    | zero =>
      intro hn i
      rw [Polynomial.eq_C_of_natDegree_le_zero (hn i), hcoeff 0 hn i, C_0]
    | succ n ih =>
      intro hn
      apply ih
      intro i
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rcases (Nat.succ_le_of_lt hN).eq_or_lt with hN' | hN'
      · rw [← hN']
        exact hcoeff (n + 1) hn i
      · exact coeff_eq_zero_of_natDegree_lt ((hn i).trans_lt hN')
  exact key (Finset.univ.sup fun i => (p i).natDegree)
    fun i => Finset.le_sup (f := fun i => (p i).natDegree) (Finset.mem_univ i)

/-- Grouping a finite exponential polynomial by the values of its exponents. -/
theorem sum_eq_sum_image_filter {ι : Type*} [DecidableEq ι] (F : Finset ι) (c : ι → ℂ)
    (q : ι → ℂ[X]) (t : ℝ) :
    ∑ i ∈ F, (q i).eval (t : ℂ) * Complex.exp (c i * (t : ℂ)) =
      ∑ v ∈ F.image c,
        (∑ i ∈ F.filter (fun i => c i = v), q i).eval (t : ℂ) * Complex.exp (v * (t : ℂ)) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := F) (t := F.image c) (g := c)
    (fun i hi => Finset.mem_image_of_mem c hi)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

/-- A finite exponential polynomial with purely imaginary exponents that tends to zero at `+∞`:
after grouping the terms with equal exponents, every grouped polynomial vanishes. -/
theorem sum_filter_eq_zero_of_tendsto {ι : Type*} [DecidableEq ι] (F : Finset ι) (c : ι → ℂ)
    (hre : ∀ i ∈ F, (c i).re = 0) (q : ι → ℂ[X])
    (h : Tendsto (fun t : ℝ => ∑ i ∈ F, (q i).eval (t : ℂ) * Complex.exp (c i * (t : ℂ)))
      atTop (𝓝 0)) (w : ℂ) :
    ∑ i ∈ F.filter (fun i => c i = w), q i = 0 := by
  classical
  let G := F.image c
  let Q : G → ℂ[X] := fun v => ∑ i ∈ F.filter (fun i => c i = v.1), q i
  have hG : ∀ v : G, (v.1).re = 0 := by
    intro v
    obtain ⟨i, hi, hv⟩ := Finset.mem_image.mp v.2
    rw [← hv]
    exact hre i hi
  have hQ := eq_zero_of_tendsto_imaginaryExpPoly (fun v : G => v.1) Subtype.val_injective hG Q
    (by
      refine h.congr fun t => ?_
      rw [sum_eq_sum_image_filter F c q t]
      exact (Finset.sum_coe_sort G fun v =>
        (∑ i ∈ F.filter (fun i => c i = v), q i).eval (t : ℂ) *
          Complex.exp (v * (t : ℂ))).symm)
  by_cases hw : w ∈ G
  · exact hQ ⟨w, hw⟩
  · have hempty : F.filter (fun i => c i = w) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun i hi hci => hw ?_
      rw [← hci]
      exact Finset.mem_image_of_mem c hi
    rw [hempty, Finset.sum_empty]

/-- **Vanishing on a ray.** Let `∑ᵢ qᵢ(t) e^{cᵢ t}` be absolutely summable with sum zero for
every `t ≥ T`, with polynomial degrees at most `d`. If the exponents of a finite set `F` of
indices are purely imaginary and every other index with `qᵢ ≠ 0` has `Re cᵢ ≤ -δ < 0`, then for
every `w` the sum of the `qᵢ`, `i ∈ F`, with `cᵢ = w` is zero. -/
theorem sum_filter_eq_zero_of_hasSum_zero {ι : Type*} [DecidableEq ι] (F : Finset ι)
    (q : ι → ℂ[X]) (c : ι → ℂ) (d : ℕ) (hd : ∀ i, (q i).natDegree ≤ d)
    (hF : ∀ i ∈ F, (c i).re = 0) {δ : ℝ} (hδ : 0 < δ)
    (hrest : ∀ i, i ∉ F → q i ≠ 0 → (c i).re ≤ -δ) (T : ℝ)
    (hT : ∀ t : ℝ, T ≤ t →
      (Summable fun i => ‖(q i).eval (t : ℂ) * Complex.exp (c i * (t : ℂ))‖) ∧
      HasSum (fun i => (q i).eval (t : ℂ) * Complex.exp (c i * (t : ℂ))) 0)
    (w : ℂ) :
    ∑ i ∈ F.filter (fun i => c i = w), q i = 0 := by
  classical
  let term (i : ι) (t : ℝ) : ℂ := (q i).eval (t : ℂ) * Complex.exp (c i * (t : ℂ))
  let rest : Set ι := {i | i ∉ F ∧ q i ≠ 0}
  have hdis : Disjoint (F : Set ι) rest := Set.disjoint_left.mpr fun _ h hr => hr.1 h
  let tail (t : ℝ) : ℂ := ∑' i : rest, term i t
  have htail : Tendsto tail atTop (𝓝 0) := by
    refine tendsto_tsum_exponentialPolynomialTail (fun i : rest => q i) (fun i => c i) d T hδ
      (fun i => hd i) (fun i => hrest i.1 i.2.1 i.2.2) ?_
    intro k
    exact (hT (T + (k.val : ℝ)) (by simp)).1.subtype rest
  have heq : ∀ᶠ t : ℝ in atTop, -tail t = ∑ i ∈ F, term i t := by
    filter_upwards [eventually_ge_atTop T] with t ht
    have hs : HasSum (fun i => term i t) 0 := (hT t ht).2
    have hsupport : Function.support (fun i => term i t) ⊆ (F : Set ι) ∪ rest := by
      intro i hi
      by_cases hmem : i ∈ F
      · exact Or.inl hmem
      · refine Or.inr ⟨hmem, ?_⟩
        intro hq
        exact hi (by simp [term, hq])
    have hsplit := Summable.tsum_union_disjoint (f := fun i => term i t) hdis
      (hs.summable.subtype _) (hs.summable.subtype _)
    have hzero : (0 : ℂ) = ∑ i ∈ F, term i t + tail t := by
      calc
        (0 : ℂ) = ∑' i : ↥((F : Set ι) ∪ rest), term i t :=
          ((tsum_subtype_eq_of_support_subset hsupport).trans hs.tsum_eq).symm
        _ = ∑' i : (F : Set ι), term i t + tail t := hsplit
        _ = ∑ i ∈ F, term i t + tail t := by rw [Finset.tsum_subtype' F (fun i => term i t)]
    linear_combination hzero
  have hfin : Tendsto (fun t : ℝ => ∑ i ∈ F, term i t) atTop (𝓝 0) := by
    have := htail.neg
    rw [neg_zero] at this
    exact this.congr' heq
  exact sum_filter_eq_zero_of_tendsto F c hF q hfin w

/-! ### Affine lines and polynomial functions -/

/-- The restriction `t ↦ p(h + t x)` of a multivariable polynomial to an affine line, as a
one-variable polynomial. -/
def affineLinePolynomial {σ : Type*} (p : MvPolynomial σ ℂ) (h x : σ → ℂ) : ℂ[X] :=
  ∑ m ∈ p.support, C (p.coeff m) * ∏ i ∈ m.support, (C (h i) + C (x i) * X) ^ (m i)

theorem eval_affineLinePolynomial {σ : Type*} (p : MvPolynomial σ ℂ) (h x : σ → ℂ) (s : ℂ) :
    (affineLinePolynomial p h x).eval s = MvPolynomial.eval (fun i => h i + x i * s) p := by
  rw [affineLinePolynomial, MvPolynomial.eval_eq, eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_mul, eval_C, eval_prod]
  simp only [eval_pow, eval_add, eval_mul, eval_C, eval_X]

theorem natDegree_affineLinePolynomial_le {σ : Type*} (p : MvPolynomial σ ℂ) (h x : σ → ℂ) :
    (affineLinePolynomial p h x).natDegree ≤ p.totalDegree := by
  unfold affineLinePolynomial
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hm)
  rw [Finsupp.sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine natDegree_pow_le.trans ?_
  have hlin : (C (h i) + C (x i) * X : ℂ[X]).natDegree ≤ 1 := by
    rw [add_comm]
    exact natDegree_linear_le
  calc
    m i * (C (h i) + C (x i) * X : ℂ[X]).natDegree ≤ m i * 1 := Nat.mul_le_mul_left _ hlin
    _ = m i := mul_one _

theorem affineLinePolynomial_zero {σ : Type*} (h x : σ → ℂ) :
    affineLinePolynomial (0 : MvPolynomial σ ℂ) h x = 0 := by
  simp [affineLinePolynomial]

/-- A multivariable polynomial evaluated at finitely many real-linear coordinates is a polynomial
function in the sense of `Langlands.Global.polynomialFunctions`. -/
theorem exists_mvPolynomial_eval_mem_polynomialFunctions {V : Type*} [AddCommGroup V]
    [Module ℝ V] {σ : Type*} (ℓ : σ → V →ₗ[ℝ] ℝ) (p : MvPolynomial σ ℂ) :
    ∃ N : ℕ, (fun v => MvPolynomial.eval (fun i => ((ℓ i v : ℝ) : ℂ)) p) ∈
      Langlands.Global.polynomialFunctions V N := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, ?_⟩
    simpa using Langlands.Global.const_mem_polynomialFunctions (V := V) a 0
  | add p q hp hq =>
    obtain ⟨N₁, h₁⟩ := hp
    obtain ⟨N₂, h₂⟩ := hq
    refine ⟨max N₁ N₂, ?_⟩
    have := (Langlands.Global.polynomialFunctions V (max N₁ N₂)).add_mem
      (Langlands.Global.polynomialFunctions_mono (le_max_left N₁ N₂) h₁)
      (Langlands.Global.polynomialFunctions_mono (le_max_right N₁ N₂) h₂)
    convert this using 1
    funext v
    simp
  | mul_X p i hp =>
    obtain ⟨N, hN⟩ := hp
    refine ⟨N + 1, ?_⟩
    have := Langlands.Global.linear_mul_mem_polynomialFunctions (ℓ i) hN
    convert this using 1
    funext v
    simp [mul_comm]

end Langlands.Analysis
