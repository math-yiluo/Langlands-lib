import Langlands.Covering.KazhdanPatterson.KPComplexNormalizedWhittakerProof
import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerContinuationStatement
import Langlands.Analysis.Meromorphic.ContinuationFactor
import Langlands.Analysis.SeveralComplex.EntireIdentity

/-!
# Analytic lemmas for the finite Whittaker coefficient

Two criteria for meromorphy in the sense of `IsMeromorphicOn`: a quotient of entire functions is
meromorphic on every open dense set on which the denominator does not vanish, and a meromorphic
function of one variable composed with an affine form is meromorphic on every open dense set of
points at which it is analytic.

For the complex local factors of Corollary II.2.4 of Kazhdan and Patterson: the reciprocals of
`Γ^n_ℂ` and of the `L`-product `∏_{α > 0} L_ℂ(|·|_ℂ ω^n_α)` are entire; `Γ^n_ℂ` is holomorphic and
nonzero, and the `L`-product is nonzero, at the parameters `t` with `Re(t_i - t_j) > -1/n` for
`i < j`; and at parameters with equal angular weights and `n(t_i - t_j) = j - i` the normalizing
factor `Γ^n_ℂ(t)⁻¹ ∏_{α > 0} L_ℂ(|·|_ℂ ω^n_α)` and the reciprocals of the Tate factors
`Γ_ℂ(n(t_i - t_j))` are positive real numbers.
-/

noncomputable section

set_option autoImplicit false

open Filter Topology Set
open scoped Manifold ComplexOrder

namespace Langlands.Analysis.Meromorphic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A function equal to a quotient `h / g` of entire functions on an open dense set `R` on which
`g` does not vanish is meromorphic with domain of holomorphy `R`. -/
theorem isMeromorphicOn_of_eqOn_div {f g h : E → ℂ} {R : Set E} (hRo : IsOpen R)
    (hRd : Dense R) (hg : Differentiable ℂ g) (hh : Differentiable ℂ h)
    (hg0 : ∀ x ∈ R, g x ≠ 0) (hf : ∀ x ∈ R, f x = h x / g x) :
    IsMeromorphicOn 𝓘(ℂ, E) f R := by
  rw [isMeromorphicOn_iff]
  refine ⟨hRo, hRd, fun x hx => ?_, fun s₀ => ?_⟩
  · have hd : DifferentiableAt ℂ (fun y => h y * (g y)⁻¹) x := (hh x).mul ((hg x).inv (hg0 x hx))
    exact hd.differentiableWithinAt.congr (fun y hy => by rw [hf y hy, div_eq_mul_inv])
      (by rw [hf x hx, div_eq_mul_inv])
  · have : Nonempty E := ⟨s₀⟩
    obtain ⟨x, hx⟩ := hRd.nonempty
    refine ⟨univ, isOpen_univ, isConnected_univ, mem_univ _, g, h, hg.differentiableOn,
      ⟨x, mem_univ _, hg0 x hx⟩, hh.differentiableOn, fun y hy => ?_⟩
    rw [hf y hy.1]
    field_simp [hg0 y hy.1]

/-- A meromorphic function `e` of one variable composed with an affine form `b + ℓ` with `ℓ ≠ 0`
is meromorphic on every open dense set of points `x` at which `e` is analytic at `b + ℓ x`. -/
theorem isMeromorphicOn_comp_affine {e : ℂ → ℂ} (he : MeromorphicOn e univ) (ℓ : E →L[ℂ] ℂ)
    (hℓ : ∃ s, ℓ s ≠ 0) (b : ℂ) {R : Set E} (hRo : IsOpen R) (hRd : Dense R)
    (hR : ∀ x ∈ R, AnalyticAt ℂ e (b + ℓ x)) :
    IsMeromorphicOn 𝓘(ℂ, E) (fun x => e (b + ℓ x)) R := by
  have hℓan (x : E) : AnalyticAt ℂ (fun y => b + ℓ y) x := analyticAt_const.add (ℓ.analyticAt x)
  rw [isMeromorphicOn_iff]
  refine ⟨hRo, hRd, fun x hx => ?_, fun x₀ => ?_⟩
  · exact ((hR x hx).comp_of_eq (hℓan x) rfl).differentiableAt.differentiableWithinAt
  · obtain ⟨k, hk⟩ := he (b + ℓ x₀) (mem_univ _)
    have hnum : AnalyticAt ℂ (fun x => (ℓ x - ℓ x₀) ^ k * e (b + ℓ x)) x₀ := by
      have h := hk.comp_of_eq (hℓan x₀) rfl
      simpa only [Function.comp_def, smul_eq_mul, add_sub_add_left_eq_sub] using h
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnum.eventually_analyticAt
    obtain ⟨s₁, hs₁⟩ := hℓ
    have hd := dense_setOf_affine_ne_zero_of_exists (ℓ : E →ₗ[ℂ] ℂ) (-ℓ x₀)
      ⟨x₀ + s₁, by simpa using hs₁⟩
    have hneBall : (Metric.ball x₀ δ).Nonempty := Metric.nonempty_ball.mpr hδ
    obtain ⟨x, hx, hxball⟩ := hd.exists_mem_open Metric.isOpen_ball hneBall
    have hx' : ℓ x - ℓ x₀ ≠ 0 := by
      simpa only [mem_ofPred_eq, ContinuousLinearMap.coe_coe, sub_eq_add_neg, add_comm] using hx
    refine ⟨Metric.ball x₀ δ, Metric.isOpen_ball, (convex_ball x₀ δ).isConnected hneBall,
      Metric.mem_ball_self hδ, fun x => (ℓ x - ℓ x₀) ^ k,
      fun x => (ℓ x - ℓ x₀) ^ k * e (b + ℓ x),
      fun x _ => (((ℓ.analyticAt x).sub analyticAt_const).pow k).differentiableAt.differentiableWithinAt,
      ⟨x, hxball, pow_ne_zero k hx'⟩,
      fun x hx => (hball hx).differentiableAt.differentiableWithinAt, fun _ _ => rfl⟩

end Langlands.Analysis.Meromorphic

namespace Langlands.KazhdanPatterson

open Langlands.LocalFactor.Archimedean

section Products

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A finite product of complex functions differentiable at a point is differentiable there. -/
theorem differentiableAt_finset_prod_fun {u : Finset ι} {g : ι → E → ℂ} {x : E}
    (h : ∀ i ∈ u, DifferentiableAt ℂ (g i) x) :
    DifferentiableAt ℂ (fun y => ∏ i ∈ u, g i y) x := by
  classical
  exact (HasFDerivAt.finsetProd fun i hi => (h i hi).hasFDerivAt).differentiableAt

/-- A finite product of differentiable complex functions is differentiable. -/
theorem differentiable_finset_prod_fun {u : Finset ι} {g : ι → E → ℂ}
    (h : ∀ i ∈ u, Differentiable ℂ (g i)) : Differentiable ℂ (fun y => ∏ i ∈ u, g i y) :=
  fun x => differentiableAt_finset_prod_fun fun i hi => h i hi x

end Products

section LocalFactors

variable {n r : ℕ}

/-- The reciprocal of the normalizing factor is `Γ^n_ℂ` times the reciprocal of the
`L`-product. -/
theorem kpComplexNormalizedWhittakerFactor_inv (k : Fin r → ℤ) (t : Fin r → ℂ) :
    (kpComplexNormalizedWhittakerFactor n k t)⁻¹ =
      kpComplexMetaplecticGammaFactor n k t * (kpComplexMetaplecticLProduct n k t)⁻¹ := by
  rw [kpComplexNormalizedWhittakerFactor, mul_inv, inv_inv]

/-- The reciprocal of `L_ℂ` is entire in the exponent. -/
theorem differentiable_kpComplexLFactor_inv (d : ℤ) :
    Differentiable ℂ (fun a => (kpComplexLFactor d a)⁻¹) := by
  have h : (fun a => (kpComplexLFactor d a)⁻¹) =
      fun a => (Real.pi : ℂ)⁻¹ * (Complex.Gammaℂ (a + (d.natAbs : ℂ) / 2))⁻¹ := by
    funext a
    rw [kpComplexLFactor, mul_inv]
  rw [h]
  exact (Complex.differentiable_Gammaℂ_inv.comp (differentiable_id.add_const _)).const_mul _

/-- The reciprocal of the `L`-product `∏_{α > 0} L_ℂ(|·|_ℂ ω^n_α)` is entire. -/
theorem differentiable_kpComplexMetaplecticLProduct_inv (k : Fin r → ℤ) :
    Differentiable ℂ (fun t => (kpComplexMetaplecticLProduct n k t)⁻¹) := by
  have h : (fun t => (kpComplexMetaplecticLProduct n k t)⁻¹) = fun t =>
      ∏ p ∈ (Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.1 < p.2),
        (kpComplexLFactor ((n : ℤ) * (k p.1 - k p.2)) (1 + (n : ℂ) * (t p.1 - t p.2)))⁻¹ := by
    funext t
    rw [kpComplexMetaplecticLProduct, Finset.prod_inv_distrib]
  rw [h]
  refine differentiable_finset_prod_fun fun p _ => ?_
  exact (differentiable_kpComplexLFactor_inv _).comp (by fun_prop)

/-- The reciprocal of `Γ^n_ℂ` is entire. -/
theorem differentiable_kpComplexMetaplecticGammaFactor_inv (k : Fin r → ℤ) :
    Differentiable ℂ (fun t => (kpComplexMetaplecticGammaFactor n k t)⁻¹) := by
  have h : (fun t => (kpComplexMetaplecticGammaFactor n k t)⁻¹) = fun t =>
      ∏ p ∈ (Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.1 < p.2),
        ∏ j ∈ Finset.Ico 1 n,
          (kpComplexLFactor (k p.1 - k p.2) (t p.1 - t p.2 + (j : ℂ) / (n : ℂ)))⁻¹ := by
    funext t
    rw [kpComplexMetaplecticGammaFactor]
    simp only [← Finset.prod_inv_distrib]
  rw [h]
  refine differentiable_finset_prod_fun fun p _ => differentiable_finset_prod_fun fun j _ => ?_
  exact (differentiable_kpComplexLFactor_inv _).comp (by fun_prop)

/-- The parameters with `Re(t_i - t_j) > -1/n` for `i < j` form an open set. -/
theorem isOpen_setOf_neg_inv_lt_re_sub (n r : ℕ) :
    IsOpen {t : Fin r → ℂ | ∀ i j : Fin r, i < j → -((n : ℝ)⁻¹) < (t i - t j).re} := by
  have h : {t : Fin r → ℂ | ∀ i j : Fin r, i < j → -((n : ℝ)⁻¹) < (t i - t j).re} =
      ⋂ i : Fin r, ⋂ j : Fin r, {t | i < j → -((n : ℝ)⁻¹) < (t i - t j).re} := by
    ext t
    simp
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i < j
  · simp only [hij, true_implies]
    exact isOpen_lt continuous_const
      (Complex.continuous_re.comp ((continuous_apply i).sub (continuous_apply j)))
  · simp only [hij, false_implies, ofPred_true, isOpen_univ]

/-- The closed dominant parameters satisfy `Re(t_i - t_j) > -1/n` for `i < j`. -/
theorem neg_inv_lt_re_sub_of_mem_closedDominant (hn : 0 < n) {t : Fin r → ℂ}
    (ht : t ∈ kpComplexClosedDominantRegion r) :
    ∀ i j : Fin r, i < j → -((n : ℝ)⁻¹) < (t i - t j).re := by
  intro i j hij
  have h1 := ht i j hij
  have h2 : 0 < ((n : ℝ)⁻¹) := inv_pos.mpr (Nat.cast_pos.mpr hn)
  linarith


/-- At parameters with `Re(t_i - t_j) > -1/n`, the Gamma functions of `Γ^n_ℂ` are evaluated in
the right half plane. -/
theorem re_pos_kpComplexMetaplecticGammaArgument {k : Fin r → ℤ} {t : Fin r → ℂ} {i j : Fin r}
    (ht : -((n : ℝ)⁻¹) < (t i - t j).re) {m : ℕ} (hm : m ∈ Finset.Ico 1 n) :
    0 < (t i - t j + (m : ℂ) / (n : ℂ) + ((k i - k j).natAbs : ℂ) / 2).re := by
  have hm' := Finset.mem_Ico.mp hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm'.1
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : ((m : ℂ) / (n : ℂ)).re = (m : ℝ) / n := by
    rw [show ((m : ℂ) / (n : ℂ)) = (((m : ℝ) / n : ℝ) : ℂ) by
      rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast], Complex.ofReal_re]
  have h2 : (((k i - k j).natAbs : ℂ) / 2).re = ((k i - k j).natAbs : ℝ) / 2 := by
    rw [show (((k i - k j).natAbs : ℂ) / 2) = ((((k i - k j).natAbs : ℝ) / 2 : ℝ) : ℂ) by
      rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat], Complex.ofReal_re]
  rw [Complex.add_re, Complex.add_re, h1, h2]
  have h3 : (n : ℝ)⁻¹ ≤ (m : ℝ) / n := by
    rw [div_eq_mul_inv]
    exact le_mul_of_one_le_left (inv_nonneg.mpr hn.le) hm1
  have h4 : (0 : ℝ) ≤ ((k i - k j).natAbs : ℝ) / 2 := by positivity
  linarith

/-- `Γ^n_ℂ` is holomorphic at the parameters with `Re(t_i - t_j) > -1/n` for `i < j`. -/
theorem differentiableAt_kpComplexMetaplecticGammaFactor (k : Fin r → ℤ) {t : Fin r → ℂ}
    (ht : ∀ i j : Fin r, i < j → -((n : ℝ)⁻¹) < (t i - t j).re) :
    DifferentiableAt ℂ (kpComplexMetaplecticGammaFactor n k) t := by
  have h : kpComplexMetaplecticGammaFactor n k = fun t =>
      ∏ p ∈ (Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.1 < p.2),
        ∏ j ∈ Finset.Ico 1 n, (Real.pi : ℂ) *
          Complex.Gammaℂ (t p.1 - t p.2 + (j : ℂ) / (n : ℂ) + ((k p.1 - k p.2).natAbs : ℂ) / 2) :=
    rfl
  rw [h]
  refine differentiableAt_finset_prod_fun fun p hp => differentiableAt_finset_prod_fun fun j hj => ?_
  have hre := re_pos_kpComplexMetaplecticGammaArgument (k := k)
    (ht p.1 p.2 (Finset.mem_filter.mp hp).2) hj
  have hf : DifferentiableAt ℂ (fun t : Fin r → ℂ =>
      t p.1 - t p.2 + (j : ℂ) / (n : ℂ) + ((k p.1 - k p.2).natAbs : ℂ) / 2) t := by
    fun_prop
  have hG : DifferentiableAt ℂ Complex.Gammaℂ
      (t p.1 - t p.2 + (j : ℂ) / (n : ℂ) + ((k p.1 - k p.2).natAbs : ℂ) / 2) :=
    differentiableAt_Gammaℂ_of_re_pos hre
  exact (hG.comp t hf).const_mul _

/-- `Γ^n_ℂ` does not vanish at the parameters with `Re(t_i - t_j) > -1/n` for `i < j`. -/
theorem kpComplexMetaplecticGammaFactor_ne_zero (k : Fin r → ℤ) {t : Fin r → ℂ}
    (ht : ∀ i j : Fin r, i < j → -((n : ℝ)⁻¹) < (t i - t j).re) :
    kpComplexMetaplecticGammaFactor n k t ≠ 0 := by
  unfold kpComplexMetaplecticGammaFactor
  refine Finset.prod_ne_zero_iff.mpr fun p hp => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  exact kpComplexLFactor_ne_zero
    (re_pos_kpComplexMetaplecticGammaArgument (ht p.1 p.2 (Finset.mem_filter.mp hp).2) hj)

/-- The `L`-product does not vanish at the parameters with `Re(t_i - t_j) > -1/n` for `i < j`. -/
theorem kpComplexMetaplecticLProduct_ne_zero (hn : 0 < n) (k : Fin r → ℤ) {t : Fin r → ℂ}
    (ht : ∀ i j : Fin r, i < j → -((n : ℝ)⁻¹) < (t i - t j).re) :
    kpComplexMetaplecticLProduct n k t ≠ 0 := by
  unfold kpComplexMetaplecticLProduct
  refine Finset.prod_ne_zero_iff.mpr fun p hp => kpComplexLFactor_ne_zero ?_
  have h := ht p.1 p.2 (Finset.mem_filter.mp hp).2
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : ((n : ℂ) * (t p.1 - t p.2)).re = n * (t p.1 - t p.2).re := by
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  have h2 : ((((n : ℤ) * (k p.1 - k p.2)).natAbs : ℂ) / 2).re =
      (((n : ℤ) * (k p.1 - k p.2)).natAbs : ℝ) / 2 := by
    rw [show ((((n : ℤ) * (k p.1 - k p.2)).natAbs : ℂ) / 2) =
      (((((n : ℤ) * (k p.1 - k p.2)).natAbs : ℝ) / 2 : ℝ) : ℂ) by
        rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat], Complex.ofReal_re]
  rw [Complex.add_re, Complex.add_re, Complex.one_re, h1, h2]
  have h3 : -1 < (n : ℝ) * (t p.1 - t p.2).re := by
    have := mul_lt_mul_of_pos_left h hn'
    rwa [mul_neg, mul_inv_cancel₀ hn'.ne'] at this
  have h4 : (0 : ℝ) ≤ (((n : ℤ) * (k p.1 - k p.2)).natAbs : ℝ) / 2 := by positivity
  linarith

/-- In the order of `ℂ` by real parts on the real axis, the reciprocal of a positive number is
positive. -/
theorem complex_inv_pos {z : ℂ} (hz : 0 < z) : 0 < z⁻¹ := by
  obtain ⟨hre, him⟩ := Complex.lt_def.mp hz
  have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← him])
  rw [hz', ← Complex.ofReal_inv]
  exact Complex.zero_lt_real.mpr (inv_pos.mpr hre)

/-- `Γ_ℂ(x) = 2 (2π)^{-x} Γ(x)` is a positive real number for real `x > 0`. -/
theorem Gammaℂ_ofReal_pos {x : ℝ} (hx : 0 < x) : 0 < Complex.Gammaℂ (x : ℂ) := by
  have h : Complex.Gammaℂ (x : ℂ) = ((2 * (2 * Real.pi) ^ (-x) * Real.Gamma x : ℝ) : ℂ) := by
    rw [Complex.Gammaℂ_def, Complex.Gamma_ofReal, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_cpow (by positivity)]
    push_cast
    ring
  rw [h]
  have := Real.Gamma_pos_of_pos hx
  exact Complex.zero_lt_real.mpr (by positivity)

/-- `L_ℂ` is a positive real number at a character whose exponent `a + |d|/2` is real and
positive. -/
theorem kpComplexLFactor_pos {d : ℤ} {a : ℂ} {x : ℝ} (hx : 0 < x)
    (ha : a + (d.natAbs : ℂ) / 2 = x) : 0 < kpComplexLFactor d a := by
  rw [kpComplexLFactor, ha]
  exact mul_pos (Complex.zero_lt_real.mpr Real.pi_pos) (Gammaℂ_ofReal_pos hx)

/-- The reciprocal of `Γ_ℂ` is a positive real number at a real point `x > 0`. -/
theorem gammaComplex_denominator_pos {z : ℂ} {x : ℝ} (hx : 0 < x) (hz : z = x) :
    0 < gammaComplex.denominator z := by
  subst hz
  exact complex_inv_pos (Gammaℂ_ofReal_pos hx)

/-- **Positivity at the exceptional parameters.** If the angular weights are equal and
`n(t_i - t_j) = j - i` for `i < j`, then `Γ^n_ℂ(t)⁻¹ ∏_{α > 0} L_ℂ(|·|_ℂ ω^n_α)` is a positive
real number. -/
theorem kpComplexNormalizedWhittakerFactor_pos {k : Fin r → ℤ} {t : Fin r → ℂ}
    (hk : ∀ i j : Fin r, i < j → k i = k j)
    (ht : ∀ i j : Fin r, i < j → (n : ℂ) * (t i - t j) = (j.val : ℂ) - i.val) :
    0 < kpComplexNormalizedWhittakerFactor n k t := by
  unfold kpComplexNormalizedWhittakerFactor kpComplexMetaplecticGammaFactor
    kpComplexMetaplecticLProduct
  refine mul_pos (complex_inv_pos (Finset.prod_pos fun p hp => Finset.prod_pos fun m hm => ?_))
    (Finset.prod_pos fun p hp => ?_)
  · have hp' := (Finset.mem_filter.mp hp).2
    have hm' := Finset.mem_Ico.mp hm
    have hn : 0 < n := by omega
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hlt : (p.1.val : ℝ) < p.2.val := by exact_mod_cast hp'
    refine kpComplexLFactor_pos (x := ((p.2.val : ℝ) - p.1.val + m) / n) ?_ ?_
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hm0 : (0 : ℝ) ≤ m := by positivity
      exact div_pos (by linarith) hn0
    · rw [hk p.1 p.2 hp', sub_self, Int.natAbs_zero, Nat.cast_zero, zero_div, add_zero]
      have h := ht p.1 p.2 hp'
      have h' : t p.1 - t p.2 = ((p.2.val : ℂ) - p.1.val) / n := by
        rw [← h]
        field_simp
      rw [h']
      push_cast
      field_simp
  · have hp' := (Finset.mem_filter.mp hp).2
    have hlt : (p.1.val : ℝ) < p.2.val := by exact_mod_cast hp'
    refine kpComplexLFactor_pos (x := 1 + ((p.2.val : ℝ) - p.1.val)) (by linarith) ?_
    rw [hk p.1 p.2 hp', sub_self, mul_zero, Int.natAbs_zero, Nat.cast_zero, zero_div, add_zero,
      ht p.1 p.2 hp']
    push_cast
    ring

end LocalFactors

end Langlands.KazhdanPatterson
