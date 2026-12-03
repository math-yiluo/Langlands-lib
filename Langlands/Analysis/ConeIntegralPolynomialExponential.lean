import Langlands.Analysis.PolynomialExponentialUniqueness
import Langlands.Analysis.PolynomialExponentialLimitProof
import Langlands.Global.AdelicTruncatedEisensteinPairing
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Polynomial exponential integrals over truncated cones

Let `E` be a finite-dimensional real space with an additive Haar measure, and `a_i, w_i`
(`i ∈ ι`) linear forms on `E` such that every family of mixed coordinates
`mixed a w S = (a_i)_{i ∈ S} ⊔ (w_i)_{i ∉ S}` is a linear isomorphism `E ≅ ℝ^ι`. Assume
`Γ(h, x) = ∏_i ([a_i(h) > 0] − [w_i(h) > x_i])` (`gammaProd`, the product form of Arthur's
`Γ'_P(H, X)`, Arthur 1981, §2) has bounded support in `h` for every `x`. Assume also that a
single real linear form `ν` is strictly negative on the inverse images of all standard basis
vectors under every `mixed a w S`. The main theorem
`coneIntegral_isPolyExpWithin` shows that `x ↦ ∫_E e^{λ(h)} p(h) Γ(h, x) dh` is a polynomial
exponential function in `PE_{≤ 2^{|ι|}(d+1)}` with exponents among the `λ ∘ conePoint S`,
for every polynomial `p` of degree at most `d` and every real-linear `λ : E → ℂ`.

* `integral_region`, `coneIntegral_eq_coneSum_of_re_pos`: the closed form for convergent exponents
  (Arthur 1981, Lemma 2.2, with a polynomial weight).
* `coneIntegral_eq_coneSum`: the closed form for all exponents nonzero on the cone directions, by
  the identity theorem along a complex line of exponents.
* `exists_coneForm`, `coneIntegral_isPolyExpWithin_of_ne_zero`: the polynomial exponential form.
* `coneIntegral_isPolyExpWithin`: all exponents, by Lapid's Lemma 1 (Lapid 2011, §4). -/

noncomputable section

open MeasureTheory Filter Topology Set

set_option autoImplicit false

namespace Langlands.Analysis.ConeIntegral

open Langlands.Global (polynomialFunctions negativeOrthantRegularizedIntegral
  negativeOrthantRegularizedIntegral_eq_integral orthantFactor hasDerivAt_orthantFactor
  integrableOn_Iic_pow_mul_cexp)

section ChangeOfVariables

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The constant `C` with `∫_E f dμ = C ∫_{ℝ^ι} f(e c) dc` for an additive Haar measure `μ` on
`E` and a linear isomorphism `e : ℝ^ι → E`. -/
def changeConst (μ : Measure E) [μ.IsAddHaarMeasure] (e : (ι → ℝ) ≃ₗ[ℝ] E) : ℝ :=
  (Measure.addHaarScalarFactor (μ.map e.toContinuousLinearEquiv.symm) volume : ℝ)

theorem changeConst_pos (μ : Measure E) [μ.IsAddHaarMeasure] (e : (ι → ℝ) ≃ₗ[ℝ] E) :
    0 < changeConst μ e := by
  exact NNReal.coe_pos.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _)

theorem map_eq_changeConst_smul (μ : Measure E) [μ.IsAddHaarMeasure] (e : (ι → ℝ) ≃ₗ[ℝ] E) :
    μ = (Measure.addHaarScalarFactor (μ.map e.toContinuousLinearEquiv.symm) volume •
      (volume : Measure (ι → ℝ))).map e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv := by
  set me := e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hν := Measure.isAddLeftInvariant_eq_smul (μ.map e.toContinuousLinearEquiv.symm)
    (volume : Measure (ι → ℝ))
  rw [← hν]
  have : (μ.map e.toContinuousLinearEquiv.symm) = μ.map me.symm := rfl
  rw [this, MeasurableEquiv.map_map_symm]

/-- **Linear change of variables.** `∫_E f dμ = C ∫_{ℝ^ι} f(y + e c) dc` with
`C = changeConst μ e`. -/
theorem integral_eq_changeConst_mul (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : (ι → ℝ) ≃ₗ[ℝ] E) (y : E) (f : E → ℂ) :
    ∫ h, f h ∂μ = (changeConst μ e : ℂ) * ∫ c, f (y + e c) := by
  rw [← integral_add_left_eq_self (μ := μ) f y]
  conv_lhs => rw [map_eq_changeConst_smul μ e]
  rw [integral_map_equiv, integral_smul_nnreal_measure]
  simp only [changeConst]
  rfl

theorem integrable_of_comp (μ : Measure E) [μ.IsAddHaarMeasure] (e : (ι → ℝ) ≃ₗ[ℝ] E) (y : E)
    {f : E → ℂ} (hf : Integrable (fun c => f (y + e c))) : Integrable f μ := by
  have h1 : Integrable (fun h => f (y + h)) μ := by
    rw [map_eq_changeConst_smul μ e, integrable_map_equiv]
    refine (integrable_smul_measure ?_ ENNReal.coe_ne_top).mpr hf
    exact ENNReal.coe_ne_zero.mpr
      (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  simpa using h1.comp_add_left (-y)

end ChangeOfVariables

section Orthant

variable {ι : Type*} [Fintype ι]

/-- Integrability of `e^{⟨z, c⟩} P(c)` on the closed negative orthant for `Re z_i > 0`. -/
theorem integrableOn_negativeOrthant {z : ι → ℂ} (hz : ∀ i, 0 < (z i).re)
    (P : MvPolynomial ι ℂ) :
    IntegrableOn (fun c : ι → ℝ => Complex.exp (∑ i, z i * c i) *
      MvPolynomial.eval (fun i => (c i : ℂ)) P) (univ.pi fun _ : ι => Iic (0 : ℝ)) := by
  have hμ : (volume : Measure (ι → ℝ)).restrict (univ.pi fun _ => Iic (0 : ℝ)) =
      Measure.pi (fun _ => (volume : Measure ℝ).restrict (Iic 0)) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  have hterm : ∀ c : ι → ℝ, Complex.exp (∑ i, z i * c i) *
      MvPolynomial.eval (fun i => (c i : ℂ)) P =
        ∑ d ∈ P.support, P.coeff d * ∏ i, ((c i : ℂ) ^ d i * Complex.exp (z i * c i)) := by
    intro c
    rw [MvPolynomial.eval_eq', Finset.mul_sum, Complex.exp_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  unfold IntegrableOn
  rw [hμ]
  simp_rw [hterm]
  refine integrable_finsetSum _ fun d _ => ?_
  exact (Integrable.fintype_prod fun i =>
    integrableOn_Iic_pow_mul_cexp (hz i) (d i)).const_mul _

/-- The open negative orthant: `∫_{c_i < 0} e^{⟨z, c⟩} P(c) dc` is the closed form. -/
theorem integral_Iio_orthant {z : ι → ℂ} (hz : ∀ i, 0 < (z i).re) (P : MvPolynomial ι ℂ) :
    ∫ c in univ.pi (fun _ : ι => Iio (0 : ℝ)), Complex.exp (∑ i, z i * c i) *
      MvPolynomial.eval (fun i => (c i : ℂ)) P = negativeOrthantRegularizedIntegral z P := by
  rw [negativeOrthantRegularizedIntegral_eq_integral hz]
  refine setIntegral_congr_set ?_
  rw [volume_pi]
  exact Measure.pi_Iio_ae_eq_pi_Iic

/-- `negativeOrthantRegularizedIntegral z` is a sum over any finite set containing the support. -/
theorem negativeOrthantRegularizedIntegral_eq_sum_of_subset (z : ι → ℂ) (P : MvPolynomial ι ℂ)
    {s : Finset (ι →₀ ℕ)} (hs : P.support ⊆ s) :
    negativeOrthantRegularizedIntegral z P =
      ∑ k ∈ s, P.coeff k * ∏ i, orthantFactor (k i) (z i) := by
  unfold negativeOrthantRegularizedIntegral
  refine Finset.sum_subset hs fun k _ hk => ?_
  rw [MvPolynomial.notMem_support_iff.mp hk, zero_mul]

theorem negativeOrthantRegularizedIntegral_add (z : ι → ℂ) (P Q : MvPolynomial ι ℂ) :
    negativeOrthantRegularizedIntegral z (P + Q) =
      negativeOrthantRegularizedIntegral z P + negativeOrthantRegularizedIntegral z Q := by
  classical
  have h1 : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have h2 : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [negativeOrthantRegularizedIntegral_eq_sum_of_subset z (P + Q) MvPolynomial.support_add,
    negativeOrthantRegularizedIntegral_eq_sum_of_subset z P h1,
    negativeOrthantRegularizedIntegral_eq_sum_of_subset z Q h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (P + Q).coeff k = P.coeff k + Q.coeff k by simp, add_mul]

theorem negativeOrthantRegularizedIntegral_C_mul (z : ι → ℂ) (a : ℂ) (P : MvPolynomial ι ℂ) :
    negativeOrthantRegularizedIntegral z (MvPolynomial.C a * P) =
      a * negativeOrthantRegularizedIntegral z P := by
  classical
  have hsub : (MvPolynomial.C a * P).support ⊆ P.support := by
    rw [MvPolynomial.C_mul']
    exact MvPolynomial.support_smul
  rw [negativeOrthantRegularizedIntegral_eq_sum_of_subset z _ hsub,
    negativeOrthantRegularizedIntegral, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.coeff_C_mul, mul_assoc]

theorem negativeOrthantRegularizedIntegral_sum {α : Type*} (z : ι → ℂ) (s : Finset α)
    (P : α → MvPolynomial ι ℂ) :
    negativeOrthantRegularizedIntegral z (∑ j ∈ s, P j) =
      ∑ j ∈ s, negativeOrthantRegularizedIntegral z (P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [negativeOrthantRegularizedIntegral]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, negativeOrthantRegularizedIntegral_add, ih]

end Orthant

section Cone

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The standard basis vector `e_i` of `ℝ^ι`, in the form used by `pi_eq_sum_univ`. -/
def bvec (i : ι) : ι → ℝ := fun j => if i = j then 1 else 0

theorem linear_apply_eq_sum {M : Type*} [AddCommGroup M] [Module ℝ M]
    (L : (ι → ℝ) →ₗ[ℝ] M) (c : ι → ℝ) : L c = ∑ i, c i • L (bvec i) :=
  LinearMap.pi_apply_eq_sum_univ L c

/-- Mixed coordinates: `(mixed a w S h)_i` is `a_i(h)` for `i ∈ S` and `w_i(h)` otherwise. -/
def mixed (a w : ι → E →ₗ[ℝ] ℝ) (S : Finset ι) : E →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.pi fun i => if i ∈ S then a i else w i

omit [Fintype ι] in
theorem mixed_apply (a w : ι → E →ₗ[ℝ] ℝ) (S : Finset ι) (h : E) (i : ι) :
    mixed a w S h i = if i ∈ S then a i h else w i h := by
  simp only [mixed, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- The product `∏_i ([a_i(h) > 0] − [w_i(h) > x_i])`. -/
def gammaProd (a w : ι → E →ₗ[ℝ] ℝ) (h : E) (x : ι → ℝ) : ℂ :=
  ∏ i, ((if 0 < a i h then 1 else 0) - (if x i < w i h then 1 else 0) : ℂ)

/-- The vertex coordinates: `0` on `S` and `x_i` off `S`. -/
def vertexCoord (S : Finset ι) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.pi fun i => if i ∈ S then 0 else LinearMap.proj i

omit [Fintype ι] in
theorem vertexCoord_apply (S : Finset ι) (x : ι → ℝ) (i : ι) :
    vertexCoord S x i = if i ∈ S then 0 else x i := by
  simp only [vertexCoord, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- The open cone `{h | mixed a w S h > vertexCoord S x}` (coordinatewise). -/
def region (a w : ι → E →ₗ[ℝ] ℝ) (S : Finset ι) (x : ι → ℝ) : Set E :=
  {h | ∀ i, vertexCoord S x i < mixed a w S h i}

/-- Expanding the product: `gammaProd a w h x = ∑_S (−1)^{|ι ∖ S|} 1_{region S x}(h)`. -/
theorem gammaProd_eq_sum (a w : ι → E →ₗ[ℝ] ℝ) (h : E) (x : ι → ℝ) :
    gammaProd a w h x = ∑ S : Finset ι,
      (-1 : ℂ) ^ (Finset.univ \ S).card * (region a w S x).indicator 1 h := by
  unfold gammaProd
  simp_rw [sub_eq_add_neg]
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.prod_neg, ← mul_assoc, mul_comm (∏ i ∈ S, _) ((-1 : ℂ) ^ _), mul_assoc]
  congr 1
  rw [← Finset.compl_eq_univ_sdiff]
  have hfi : ∀ i, (if vertexCoord S x i < mixed a w S h i then (1 : ℂ) else 0) =
      if i ∈ S then (if 0 < a i h then 1 else 0) else (if x i < w i h then 1 else 0) := by
    intro i
    rw [vertexCoord_apply, mixed_apply]
    split_ifs <;> rfl
  have hind : (region a w S x).indicator 1 h =
      ∏ i, (if vertexCoord S x i < mixed a w S h i then (1 : ℂ) else 0) := by
    rw [Fintype.prod_boole]
    simp [region, Set.indicator_apply]
  rw [hind, ← Finset.prod_mul_prod_compl S]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [hfi, ite_eq_left hi]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [hfi, ite_eq_right (Finset.mem_compl.mp hi)]

variable {a w : ι → E →ₗ[ℝ] ℝ}

/-- The mixed coordinates as a linear isomorphism. -/
def mixedEquiv (hb : ∀ S : Finset ι, Function.Bijective (mixed a w S)) (S : Finset ι) :
    E ≃ₗ[ℝ] (ι → ℝ) :=
  LinearEquiv.ofBijective (mixed a w S) (hb S)

/-- The vertex of the cone `region a w S x`, as a linear function of `x`. -/
def conePoint (hb : ∀ S : Finset ι, Function.Bijective (mixed a w S)) (S : Finset ι) :
    (ι → ℝ) →ₗ[ℝ] E :=
  (mixedEquiv hb S).symm.toLinearMap ∘ₗ vertexCoord S

/-- The parametrization `c ↦ (mixed a w S)⁻¹(−c)` of the cone directions. -/
def coneEquiv (hb : ∀ S : Finset ι, Function.Bijective (mixed a w S)) (S : Finset ι) :
    (ι → ℝ) ≃ₗ[ℝ] E :=
  (LinearEquiv.neg ℝ).trans (mixedEquiv hb S).symm

omit [Fintype ι] in
theorem mixed_conePoint_add_coneEquiv (hb : ∀ S : Finset ι, Function.Bijective (mixed a w S))
    (S : Finset ι) (x c : ι → ℝ) :
    mixed a w S (conePoint hb S x + coneEquiv hb S c) = vertexCoord S x - c := by
  have hm : ∀ v, mixed a w S ((mixedEquiv hb S).symm v) = v := fun v =>
    (mixedEquiv hb S).apply_symm_apply v
  simp only [conePoint, coneEquiv, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.trans_apply, LinearEquiv.neg_apply, map_add, hm, sub_eq_add_neg]

omit [Fintype ι] in
theorem conePoint_add_coneEquiv_mem_region_iff
    (hb : ∀ S : Finset ι, Function.Bijective (mixed a w S)) (S : Finset ι) (x c : ι → ℝ) :
    conePoint hb S x + coneEquiv hb S c ∈ region a w S x ↔
      c ∈ Set.univ.pi fun _ : ι => Iio (0 : ℝ) := by
  simp only [region, Set.mem_ofPred_eq, mixed_conePoint_add_coneEquiv, Pi.sub_apply,
    Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Iio]
  constructor
  · intro hc i
    linarith [hc i]
  · intro hc i
    linarith [hc i]

variable [MeasurableSpace E] [BorelSpace E]

/-- **One cone.** If `p(v + coneEquiv c) = P(c)` for the vertex `v` and `Re λ(coneEquiv e_i) > 0`,
the integral of `e^{λ} p` over `region a w S x` is `C · e^{λ(v)} · RegInt(λ(coneEquiv e_·), P)`. -/
theorem integral_region (hb : ∀ S : Finset ι, Function.Bijective (mixed a w S))
    (μ : Measure E) [μ.IsAddHaarMeasure] (S : Finset ι) (x : ι → ℝ) (lam : E →ₗ[ℝ] ℂ)
    (p : E → ℂ) (P : MvPolynomial ι ℂ)
    (hP : ∀ c, p (conePoint hb S x + coneEquiv hb S c) =
      MvPolynomial.eval (fun i => (c i : ℂ)) P)
    (hz : ∀ i, 0 < (lam (coneEquiv hb S (bvec i))).re) :
    Integrable ((region a w S x).indicator fun h => Complex.exp (lam h) * p h) μ ∧
    ∫ h, (region a w S x).indicator (fun h => Complex.exp (lam h) * p h) h ∂μ =
      (changeConst μ (coneEquiv hb S) : ℂ) * Complex.exp (lam (conePoint hb S x)) *
        negativeOrthantRegularizedIntegral (fun i => lam (coneEquiv hb S (bvec i))) P := by
  set y := conePoint hb S x
  set e := coneEquiv hb S
  set z : ι → ℂ := fun i => lam (e (bvec i))
  have hlin : ∀ c, lam (e c) = ∑ i, z i * c i := by
    intro c
    rw [show lam (e c) = (lam ∘ₗ e.toLinearMap) c from rfl, linear_apply_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.real_smul, mul_comm]
    rfl
  have key : ∀ c, (region a w S x).indicator (fun h => Complex.exp (lam h) * p h) (y + e c) =
      Complex.exp (lam y) * (Set.univ.pi fun _ : ι => Iio (0 : ℝ)).indicator
        (fun c => Complex.exp (∑ i, z i * c i) * MvPolynomial.eval (fun i => (c i : ℂ)) P) c := by
    intro c
    by_cases hc : c ∈ Set.univ.pi fun _ : ι => Iio (0 : ℝ)
    · have hmem : y + e c ∈ region a w S x :=
        (conePoint_add_coneEquiv_mem_region_iff hb S x c).mpr hc
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hc, map_add, Complex.exp_add, hlin,
        hP, mul_assoc]
    · have hmem : y + e c ∉ region a w S x :=
        fun h' => hc ((conePoint_add_coneEquiv_mem_region_iff hb S x c).mp h')
      rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hc, mul_zero]
  have hmeas : MeasurableSet (Set.univ.pi fun _ : ι => Iio (0 : ℝ)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Iio
  have hint : IntegrableOn (fun c : ι → ℝ => Complex.exp (∑ i, z i * c i) *
      MvPolynomial.eval (fun i => (c i : ℂ)) P) (Set.univ.pi fun _ : ι => Iio (0 : ℝ)) :=
    (integrableOn_negativeOrthant hz P).mono_set
      (Set.pi_mono fun _ _ => Set.Iio_subset_Iic_self)
  constructor
  · refine integrable_of_comp μ e y ?_
    simp_rw [key]
    exact ((integrable_indicator_iff hmeas).mpr hint).const_mul _
  · rw [integral_eq_changeConst_mul μ e y]
    simp_rw [key]
    rw [integral_const_mul, integral_indicator hmeas, integral_Iio_orthant hz P, mul_assoc]

end Cone

section ConeIntegral

open Langlands.Analysis.PolyExpLimit (pol_mono const_mem_pol form_mem_pol mul_mem_pol)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {a w : ι → E →ₗ[ℝ] ℝ}

/-- The integral `∫_E e^{λ(h)} p(h) Γ(h, x) dμ(h)` with `Γ = gammaProd a w`. -/
def coneIntegral (μ : Measure E) (a w : ι → E →ₗ[ℝ] ℝ) (lam : E →ₗ[ℝ] ℂ) (p : E → ℂ)
    (x : ι → ℝ) : ℂ :=
  ∫ h, Complex.exp (lam h) * p h * gammaProd a w h x ∂μ

/-- The closed form of `coneIntegral`, given polynomials `P S` with
`p(conePoint x + coneEquiv c) = P S (c)`. -/
def coneSum (hb : ∀ S : Finset ι, Function.Bijective (mixed a w S)) (μ : Measure E)
    [μ.IsAddHaarMeasure] (lam : E →ₗ[ℝ] ℂ) (P : Finset ι → MvPolynomial ι ℂ) (x : ι → ℝ) : ℂ :=
  ∑ S : Finset ι, (-1 : ℂ) ^ (Finset.univ \ S).card *
    ((changeConst μ (coneEquiv hb S) : ℂ) * Complex.exp (lam (conePoint hb S x)) *
      negativeOrthantRegularizedIntegral (fun i => lam (coneEquiv hb S (bvec i))) (P S))

/-- **Convergent case.** If `Re λ(coneEquiv e_i) > 0` for every cone, `coneIntegral = coneSum`. -/
theorem coneIntegral_eq_coneSum_of_re_pos (hb : ∀ S : Finset ι, Function.Bijective (mixed a w S))
    (μ : Measure E) [μ.IsAddHaarMeasure] (lam : E →ₗ[ℝ] ℂ) (p : E → ℂ) (x : ι → ℝ)
    (P : Finset ι → MvPolynomial ι ℂ)
    (hP : ∀ S c, p (conePoint hb S x + coneEquiv hb S c) =
      MvPolynomial.eval (fun i => (c i : ℂ)) (P S))
    (hz : ∀ S i, 0 < (lam (coneEquiv hb S (bvec i))).re) :
    coneIntegral μ a w lam p x = coneSum hb μ lam P x := by
  unfold coneIntegral coneSum
  have hexp : ∀ h, Complex.exp (lam h) * p h * gammaProd a w h x = ∑ S : Finset ι,
      (-1 : ℂ) ^ (Finset.univ \ S).card *
        (region a w S x).indicator (fun h => Complex.exp (lam h) * p h) h := by
    intro h
    rw [gammaProd_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hh : h ∈ region a w S x
    · rw [Set.indicator_of_mem hh, Set.indicator_of_mem hh, Pi.one_apply]
      ring
    · rw [Set.indicator_of_notMem hh, Set.indicator_of_notMem hh]
      ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun S _ =>
    ((integral_region hb μ S x lam p (P S) (hP S) (hz S)).1.const_mul _)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [integral_const_mul, (integral_region hb μ S x lam p (P S) (hP S) (hz S)).2]

/-- For `p = ∏_j ℓ_j`, the polynomial `P` with `p(y + coneEquiv c) = P(c)`. -/
def genPoly (hb : ∀ S : Finset ι, Function.Bijective (mixed a w S)) {k : ℕ}
    (ℓ : Fin k → E →ₗ[ℝ] ℝ) (S : Finset ι) (y : E) : MvPolynomial ι ℂ :=
  ∏ j, (MvPolynomial.C ((ℓ j y : ℝ) : ℂ) +
    ∑ i, MvPolynomial.C ((ℓ j (coneEquiv hb S (bvec i)) : ℝ) : ℂ) * MvPolynomial.X i)

omit [MeasurableSpace E] [BorelSpace E] in
theorem eval_genPoly (hb : ∀ S : Finset ι, Function.Bijective (mixed a w S)) {k : ℕ}
    (ℓ : Fin k → E →ₗ[ℝ] ℝ) (S : Finset ι) (y : E) (c : ι → ℝ) :
    MvPolynomial.eval (fun i => (c i : ℂ)) (genPoly hb ℓ S y) =
      ∏ j, ((ℓ j (y + coneEquiv hb S c) : ℝ) : ℂ) := by
  simp only [genPoly, map_prod, map_add, map_sum, map_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [show ℓ j (coneEquiv hb S c) = (ℓ j ∘ₗ (coneEquiv hb S).toLinearMap) c from rfl,
    linear_apply_eq_sum]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_eq_mul, Function.comp_apply]
  push_cast
  ring

omit [MeasurableSpace E] [BorelSpace E] in
theorem negativeOrthantRegularizedIntegral_genPoly
    (hb : ∀ S : Finset ι, Function.Bijective (mixed a w S)) {k : ℕ}
    (ℓ : Fin k → E →ₗ[ℝ] ℝ) (S : Finset ι) (y : E) (z : ι → ℂ) :
    negativeOrthantRegularizedIntegral z (genPoly hb ℓ S y) =
      ∑ J : Finset (Fin k), (∏ j ∈ J, ((ℓ j y : ℝ) : ℂ)) *
        negativeOrthantRegularizedIntegral z (∏ j ∈ Finset.univ \ J,
          ∑ i, MvPolynomial.C ((ℓ j (coneEquiv hb S (bvec i)) : ℝ) : ℂ) * MvPolynomial.X i) := by
  rw [genPoly, Finset.prod_add, Finset.powerset_univ, negativeOrthantRegularizedIntegral_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← map_prod MvPolynomial.C, negativeOrthantRegularizedIntegral_C_mul]

theorem prod_finset_mem_pol {V : Type*} [AddCommGroup V] [Module ℝ V] {α : Type*}
    (s : Finset α) (ℓ : α → V →ₗ[ℝ] ℝ) :
    (fun v => ∏ j ∈ s, ((ℓ j v : ℝ) : ℂ)) ∈ polynomialFunctions V s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const_mem_pol (V := V) 0 (1 : ℂ)
  | insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj]
    have h := mul_mem_pol (form_mem_pol (ℓ j)) ih
    rw [add_comm] at h
    convert h using 1
    funext v
    simp [Finset.prod_insert hj]

variable [FiniteDimensional ℝ E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_of_mem_pol {d : ℕ} {p : E → ℂ} (hp : p ∈ polynomialFunctions E d) :
    Continuous p := by
  induction hp using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, -, ℓ, rfl⟩ := hf
    exact continuous_finsetProd _ fun j _ =>
      Complex.continuous_ofReal.comp (ℓ j).continuous_of_finiteDimensional
  | zero => exact continuous_const
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.const_smul c

omit [DecidableEq ι] in
theorem measurable_gammaProd (a w : ι → E →ₗ[ℝ] ℝ) (x : ι → ℝ) :
    Measurable fun h => gammaProd a w h x := by
  unfold gammaProd
  refine Finset.measurable_fun_prod _ fun i _ => ?_
  have ha := (a i).continuous_of_finiteDimensional.measurable
  have hw := (w i).continuous_of_finiteDimensional.measurable
  exact (Measurable.ite (measurableSet_lt measurable_const ha) measurable_const
    measurable_const).sub
    (Measurable.ite (measurableSet_lt measurable_const hw) measurable_const measurable_const)

omit [DecidableEq ι] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem norm_gammaProd_le (a w : ι → E →ₗ[ℝ] ℝ) (h : E) (x : ι → ℝ) :
    ‖gammaProd a w h x‖ ≤ 1 := by
  unfold gammaProd
  rw [norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  split_ifs <;> norm_num

omit [DecidableEq ι] in
theorem integrable_of_le_indicator (μ : Measure E) [μ.IsAddHaarMeasure] {F : E → ℂ}
    (hF : AEStronglyMeasurable F μ) (R B : ℝ)
    (hle : ∀ h, ‖F h‖ ≤ (Metric.closedBall (0 : E) R).indicator (fun _ => B) h) :
    Integrable F μ := by
  refine Integrable.mono' ?_ hF (ae_of_all _ hle)
  exact (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const measure_closedBall_lt_top.ne)

omit [DecidableEq ι] [MeasurableSpace E] [BorelSpace E] in
/-- A function continuous on `ℂ × E` times `Γ(·, x)` is bounded, uniformly for the parameter in a
compact set, by a constant times the indicator of a ball. -/
theorem exists_bound_indicator
    (hbdd : ∀ x : ι → ℝ, ∃ R : ℝ, ∀ h, gammaProd a w h x ≠ 0 → ‖h‖ ≤ R) (x : ι → ℝ)
    {G : ℂ × E → ℂ} (hG : Continuous G) {K : Set ℂ} (hK : IsCompact K) :
    ∃ R B : ℝ, ∀ t ∈ K, ∀ h, ‖G (t, h) * gammaProd a w h x‖ ≤
      (Metric.closedBall (0 : E) R).indicator (fun _ => B) h := by
  obtain ⟨R, hR⟩ := hbdd x
  obtain ⟨B, hB⟩ := (hK.prod (isCompact_closedBall (0 : E) R)).exists_bound_of_continuousOn
    hG.continuousOn
  refine ⟨R, B, fun t ht h => ?_⟩
  by_cases hh : h ∈ Metric.closedBall (0 : E) R
  · rw [Set.indicator_of_mem hh, norm_mul]
    have h1 := hB (t, h) ⟨ht, hh⟩
    calc ‖G (t, h)‖ * ‖gammaProd a w h x‖ ≤ B * 1 :=
          mul_le_mul h1 (norm_gammaProd_le a w h x) (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = B := mul_one B
  · have h0 : gammaProd a w h x = 0 := by
      by_contra hne
      exact hh (mem_closedBall_zero_iff.mpr (hR h hne))
    rw [Set.indicator_of_notMem hh, h0, mul_zero, norm_zero]

omit [DecidableEq ι] in
theorem integrable_coneIntegrand (μ : Measure E) [μ.IsAddHaarMeasure]
    (hbdd : ∀ x : ι → ℝ, ∃ R : ℝ, ∀ h, gammaProd a w h x ≠ 0 → ‖h‖ ≤ R)
    {p : E → ℂ} (hp : Continuous p) (lam : E →ₗ[ℝ] ℂ) (x : ι → ℝ) :
    Integrable (fun h => Complex.exp (lam h) * p h * gammaProd a w h x) μ := by
  have hl := lam.continuous_of_finiteDimensional
  obtain ⟨R, B, hRB⟩ := exists_bound_indicator hbdd x
    (G := fun q : ℂ × E => Complex.exp (lam q.2) * p q.2)
    ((Complex.continuous_exp.comp (hl.comp continuous_snd)).mul (hp.comp continuous_snd))
    (isCompact_singleton (x := (0 : ℂ)))
  refine integrable_of_le_indicator μ ?_ R B fun h => hRB 0 rfl h
  exact ((Complex.continuous_exp.comp hl).mul hp).aestronglyMeasurable.mul
    (measurable_gammaProd a w x).aestronglyMeasurable

omit [DecidableEq ι] in
/-- **Holomorphy in the exponent.** `t ↦ coneIntegral (λ + t ν') p x` is complex differentiable. -/
theorem hasDerivAt_coneIntegral (μ : Measure E) [μ.IsAddHaarMeasure]
    (hbdd : ∀ x : ι → ℝ, ∃ R : ℝ, ∀ h, gammaProd a w h x ≠ 0 → ‖h‖ ≤ R)
    {p : E → ℂ} (hp : Continuous p) (lam ν' : E →ₗ[ℝ] ℂ) (x : ι → ℝ) (t₀ : ℂ) :
    HasDerivAt (fun t : ℂ => coneIntegral μ a w (lam + t • ν') p x)
      (∫ h, ν' h * (Complex.exp ((lam + t₀ • ν') h) * p h * gammaProd a w h x) ∂μ) t₀ := by
  have happ : ∀ (t : ℂ) (h : E), (lam + t • ν') h = lam h + t * ν' h := fun t h => by
    simp [smul_eq_mul]
  have hl := lam.continuous_of_finiteDimensional
  have hn := ν'.continuous_of_finiteDimensional
  have hG0 : Continuous fun q : ℂ × E => Complex.exp (lam q.2 + q.1 * ν' q.2) * p q.2 :=
    (Complex.continuous_exp.comp ((hl.comp continuous_snd).add
      (continuous_fst.mul (hn.comp continuous_snd)))).mul (hp.comp continuous_snd)
  have hG1 : Continuous fun q : ℂ × E =>
      ν' q.2 * (Complex.exp (lam q.2 + q.1 * ν' q.2) * p q.2) :=
    (hn.comp continuous_snd).mul hG0
  obtain ⟨R1, B1, hB1⟩ := exists_bound_indicator hbdd x hG1 (isCompact_closedBall t₀ 1)
  have hmeasF : ∀ t : ℂ, AEStronglyMeasurable
      (fun h => Complex.exp ((lam + t • ν') h) * p h * gammaProd a w h x) μ := by
    intro t
    simp_rw [happ]
    exact ((Complex.continuous_exp.comp (hl.add (continuous_const.mul hn))).mul
      hp).aestronglyMeasurable.mul (measurable_gammaProd a w x).aestronglyMeasurable
  have hmeasF' : AEStronglyMeasurable
      (fun h => ν' h * (Complex.exp ((lam + t₀ • ν') h) * p h * gammaProd a w h x)) μ :=
    hn.aestronglyMeasurable.mul (hmeasF t₀)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t h => Complex.exp ((lam + t • ν') h) * p h * gammaProd a w h x)
    (F' := fun t h => ν' h * (Complex.exp ((lam + t • ν') h) * p h * gammaProd a w h x))
    (x₀ := t₀) (bound := (Metric.closedBall (0 : E) R1).indicator fun _ => B1)
    (Metric.ball_mem_nhds t₀ one_pos) (Eventually.of_forall hmeasF)
    (integrable_coneIntegrand μ hbdd hp _ x) hmeasF'
    (ae_of_all _ fun h t ht => by
      have := hB1 t (Metric.ball_subset_closedBall ht) h
      simp only [happ] at this ⊢
      convert this using 2
      ring)
    ((integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne))
    (ae_of_all _ fun h t _ => by
      have hd : HasDerivAt (fun t : ℂ => lam h + t * ν' h) (ν' h) t := by
        simpa using ((hasDerivAt_id t).mul_const (ν' h)).const_add (lam h)
      have := ((hd.cexp).mul_const (p h)).mul_const (gammaProd a w h x)
      simp only [happ]
      convert this using 1
      ring)
  exact key.2

omit [DecidableEq ι] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem differentiableAt_negativeOrthantRegularizedIntegral {z : ℂ → ι → ℂ} {t₀ : ℂ}
    (hd : ∀ i, DifferentiableAt ℂ (fun t => z t i) t₀) (hz : ∀ i, z t₀ i ≠ 0)
    (P : MvPolynomial ι ℂ) :
    DifferentiableAt ℂ (fun t => negativeOrthantRegularizedIntegral (z t) P) t₀ := by
  unfold negativeOrthantRegularizedIntegral
  refine DifferentiableAt.fun_sum fun k _ => (DifferentiableAt.fun_finsetProd fun i _ => ?_).const_mul _
  have h1 : DifferentiableAt ℂ (orthantFactor (k i) ∘ fun t => z t i) t₀ :=
    (hasDerivAt_orthantFactor (hz i) (k i)).differentiableAt.comp t₀ (hd i)
  exact h1

/-- **Identity theorem.** If some real linear form `ν` is positive on all cone directions
`coneEquiv e_i` and `λ(coneEquiv e_i) ≠ 0` for every cone, then `coneIntegral = coneSum`: both
sides are holomorphic in `t` along `λ + t ν` off a countable closed set and agree for `Re t`
large. -/
theorem coneIntegral_eq_coneSum (hb : ∀ S : Finset ι, Function.Bijective (mixed a w S))
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (hbdd : ∀ x : ι → ℝ, ∃ R : ℝ, ∀ h, gammaProd a w h x ≠ 0 → ‖h‖ ≤ R)
    (ν : E →ₗ[ℝ] ℝ) (hν : ∀ S i, 0 < ν (coneEquiv hb S (bvec i)))
    {p : E → ℂ} (hp : Continuous p) (x : ι → ℝ) (P : Finset ι → MvPolynomial ι ℂ)
    (hP : ∀ S c, p (conePoint hb S x + coneEquiv hb S c) =
      MvPolynomial.eval (fun i => (c i : ℂ)) (P S))
    (lam : E →ₗ[ℝ] ℂ) (hlam : ∀ S i, lam (coneEquiv hb S (bvec i)) ≠ 0) :
    coneIntegral μ a w lam p x = coneSum hb μ lam P x := by
  set ν' : E →ₗ[ℝ] ℂ := Complex.ofRealCLM.toLinearMap ∘ₗ ν with hν'
  have happ : ∀ (t : ℂ) (h : E), (lam + t • ν') h = lam h + t * (ν h : ℂ) := fun t h => by
    simp [ν', smul_eq_mul]
  set Z : Set ℂ := ⋃ S : Finset ι, ⋃ i : ι,
    {t : ℂ | lam (coneEquiv hb S (bvec i)) + t * (ν (coneEquiv hb S (bvec i)) : ℂ) = 0} with hZ
  have hZc : Z.Countable := by
    refine Set.countable_iUnion fun S => Set.countable_iUnion fun i => ?_
    refine Set.Subsingleton.countable fun t ht s hs => ?_
    have hne : ((ν (coneEquiv hb S (bvec i)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hν S i).ne'
    have ht' : lam (coneEquiv hb S (bvec i)) + t * (ν (coneEquiv hb S (bvec i)) : ℂ) = 0 := ht
    have hs' : lam (coneEquiv hb S (bvec i)) + s * (ν (coneEquiv hb S (bvec i)) : ℂ) = 0 := hs
    exact mul_right_cancel₀ hne (by linear_combination ht' - hs')
  have hZcl : IsClosed Z :=
    isClosed_iUnion_of_finite fun S => isClosed_iUnion_of_finite fun i =>
      isClosed_eq (by fun_prop) continuous_const
  have hU : IsOpen Zᶜ := hZcl.isOpen_compl
  have hUc : IsPreconnected Zᶜ :=
    (hZc.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have hmemU : ∀ t : ℂ, t ∈ Zᶜ ↔
      ∀ S i, lam (coneEquiv hb S (bvec i)) + t * (ν (coneEquiv hb S (bvec i)) : ℂ) ≠ 0 := by
    intro t
    simp [hZ]
  have hf : AnalyticOnNhd ℂ (fun t : ℂ => coneIntegral μ a w (lam + t • ν') p x) Zᶜ :=
    DifferentiableOn.analyticOnNhd (fun t _ =>
      (hasDerivAt_coneIntegral μ hbdd hp lam ν' x t).differentiableAt.differentiableWithinAt) hU
  have hgfun : (fun t : ℂ => coneSum hb μ (lam + t • ν') P x) = fun t => ∑ S : Finset ι,
      (-1 : ℂ) ^ (Finset.univ \ S).card * ((changeConst μ (coneEquiv hb S) : ℂ) *
        Complex.exp (lam (conePoint hb S x) + t * (ν (conePoint hb S x) : ℂ)) *
        negativeOrthantRegularizedIntegral
          (fun i => lam (coneEquiv hb S (bvec i)) + t * (ν (coneEquiv hb S (bvec i)) : ℂ))
          (P S)) := by
    funext t
    simp only [coneSum, happ]
  have hg : AnalyticOnNhd ℂ (fun t : ℂ => coneSum hb μ (lam + t • ν') P x) Zᶜ := by
    rw [hgfun]
    refine DifferentiableOn.analyticOnNhd (fun t ht => DifferentiableAt.differentiableWithinAt ?_) hU
    refine DifferentiableAt.fun_sum fun S _ => DifferentiableAt.const_mul ?_ _
    refine DifferentiableAt.mul (DifferentiableAt.const_mul (by fun_prop) _) ?_
    exact differentiableAt_negativeOrthantRegularizedIntegral
      (z := fun t i => lam (coneEquiv hb S (bvec i)) + t * (ν (coneEquiv hb S (bvec i)) : ℂ))
      (fun i => by fun_prop) (fun i => (hmemU t).mp ht S i) (P S)
  have hre : ∀ (t : ℝ) (S : Finset ι) (i : ι),
      (lam (coneEquiv hb S (bvec i)) + (t : ℂ) * (ν (coneEquiv hb S (bvec i)) : ℂ)).re =
        (lam (coneEquiv hb S (bvec i))).re + t * ν (coneEquiv hb S (bvec i)) := by
    intro t S i
    simp [Complex.add_re, Complex.mul_re]
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : ℝ, ∀ S i,
      0 < (lam (coneEquiv hb S (bvec i))).re + t₁ * ν (coneEquiv hb S (bvec i)) := by
    have hev : ∀ᶠ t : ℝ in atTop, ∀ S i,
        0 < (lam (coneEquiv hb S (bvec i))).re + t * ν (coneEquiv hb S (bvec i)) := by
      rw [Filter.eventually_all]
      intro S
      rw [Filter.eventually_all]
      intro i
      filter_upwards [eventually_gt_atTop
        (-(lam (coneEquiv hb S (bvec i))).re / ν (coneEquiv hb S (bvec i)))] with t ht
      have := (div_lt_iff₀ (hν S i)).mp ht
      linarith
    exact hev.exists
  set Ω : Set ℂ := ⋂ S : Finset ι, ⋂ i : ι,
    {t : ℂ | 0 < (lam (coneEquiv hb S (bvec i)) + t * (ν (coneEquiv hb S (bvec i)) : ℂ)).re}
    with hΩdef
  have hΩ : IsOpen Ω := isOpen_iInter_of_finite fun S => isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (by fun_prop)
  have ht₁Ω : (t₁ : ℂ) ∈ Ω := by
    simp only [hΩdef, Set.mem_iInter, Set.mem_ofPred_eq]
    intro S i
    rw [hre]
    exact ht₁ S i
  have ht₁U : (t₁ : ℂ) ∈ Zᶜ := by
    rw [hmemU]
    intro S i h0
    have h1 := ht₁ S i
    rw [← hre t₁ S i, h0, Complex.zero_re] at h1
    exact lt_irrefl _ h1
  have hfg : (fun t : ℂ => coneIntegral μ a w (lam + t • ν') p x) =ᶠ[𝓝 (t₁ : ℂ)]
      (fun t : ℂ => coneSum hb μ (lam + t • ν') P x) := by
    filter_upwards [hΩ.mem_nhds ht₁Ω] with t ht
    refine coneIntegral_eq_coneSum_of_re_pos hb μ (lam + t • ν') p x P hP fun S i => ?_
    simp only [hΩdef, Set.mem_iInter, Set.mem_ofPred_eq] at ht
    rw [happ]
    exact ht S i
  have h0U : (0 : ℂ) ∈ Zᶜ := by
    rw [hmemU]
    intro S i
    simpa using hlam S i
  have := hf.eqOn_of_preconnected_of_eventuallyEq hg hUc ht₁U hfg h0U
  simpa using this

omit [DecidableEq ι] in
theorem coneIntegral_add (μ : Measure E) [μ.IsAddHaarMeasure]
    (hbdd : ∀ x : ι → ℝ, ∃ R : ℝ, ∀ h, gammaProd a w h x ≠ 0 → ‖h‖ ≤ R) (lam : E →ₗ[ℝ] ℂ)
    {f g : E → ℂ} (hf : Continuous f) (hg : Continuous g) (x : ι → ℝ) :
    coneIntegral μ a w lam (f + g) x = coneIntegral μ a w lam f x + coneIntegral μ a w lam g x := by
  unfold coneIntegral
  rw [← integral_add (integrable_coneIntegrand μ hbdd hf lam x)
    (integrable_coneIntegrand μ hbdd hg lam x)]
  congr 1
  funext h
  simp only [Pi.add_apply]
  ring

omit [DecidableEq ι] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem coneIntegral_smul (μ : Measure E) (lam : E →ₗ[ℝ] ℂ) (c : ℂ) (f : E → ℂ) (x : ι → ℝ) :
    coneIntegral μ a w lam (c • f) x = c * coneIntegral μ a w lam f x := by
  unfold coneIntegral
  rw [← integral_const_mul]
  congr 1
  funext h
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **Cone form.** For a polynomial function `p` of degree at most `d` and `λ` nonzero on every
cone direction, `coneIntegral λ p x = ∑_S Q_S(x) e^{λ(conePoint S x)}` with polynomial functions
`Q_S` of degree at most `d`. -/
theorem exists_coneForm (hb : ∀ S : Finset ι, Function.Bijective (mixed a w S))
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (hbdd : ∀ x : ι → ℝ, ∃ R : ℝ, ∀ h, gammaProd a w h x ≠ 0 → ‖h‖ ≤ R)
    (ν : E →ₗ[ℝ] ℝ) (hν : ∀ S i, 0 < ν (coneEquiv hb S (bvec i)))
    (lam : E →ₗ[ℝ] ℂ) (hlam : ∀ S i, lam (coneEquiv hb S (bvec i)) ≠ 0) {d : ℕ} {p : E → ℂ}
    (hp : p ∈ polynomialFunctions E d) :
    ∃ Q : Finset ι → (ι → ℝ) → ℂ, (∀ S, Q S ∈ polynomialFunctions (ι → ℝ) d) ∧
      ∀ x, coneIntegral μ a w lam p x = ∑ S, Q S x * Complex.exp (lam (conePoint hb S x)) := by
  induction hp using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, hk, ℓ, rfl⟩ := hf
    set N : Finset ι → Finset (Fin k) → ℂ := fun S J =>
      negativeOrthantRegularizedIntegral (fun i => lam (coneEquiv hb S (bvec i)))
        (∏ j ∈ Finset.univ \ J,
          ∑ i, MvPolynomial.C ((ℓ j (coneEquiv hb S (bvec i)) : ℝ) : ℂ) * MvPolynomial.X i)
      with hN
    refine ⟨fun S x => (-1 : ℂ) ^ (Finset.univ \ S).card * (changeConst μ (coneEquiv hb S) : ℂ) *
      ∑ J : Finset (Fin k), (∏ j ∈ J, ((ℓ j (conePoint hb S x) : ℝ) : ℂ)) * N S J,
      fun S => ?_, fun x => ?_⟩
    · have hmem : ∀ J : Finset (Fin k), (fun x : ι → ℝ => ∏ j ∈ J,
          ((ℓ j (conePoint hb S x) : ℝ) : ℂ)) ∈ polynomialFunctions (ι → ℝ) d := fun J =>
        pol_mono (((Finset.card_le_univ J).trans_eq (Fintype.card_fin k)).trans hk)
          (prod_finset_mem_pol J fun j => ℓ j ∘ₗ conePoint hb S)
      have h := Submodule.smul_mem _
        ((-1 : ℂ) ^ (Finset.univ \ S).card * (changeConst μ (coneEquiv hb S) : ℂ))
        (Submodule.sum_mem _ fun J (_ : J ∈ Finset.univ) =>
          Submodule.smul_mem _ (N S J) (hmem J))
      convert h using 1
      funext x
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun J _ => ?_
      ring
    · have hpc : Continuous fun h : E => ∏ j, ((ℓ j h : ℝ) : ℂ) :=
        continuous_finsetProd _ fun j _ =>
          Complex.continuous_ofReal.comp (ℓ j).continuous_of_finiteDimensional
      rw [coneIntegral_eq_coneSum hb μ hbdd ν hν hpc x
        (fun S => genPoly hb ℓ S (conePoint hb S x)) (fun S c => (eval_genPoly hb ℓ S _ c).symm)
        lam hlam]
      unfold coneSum
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [negativeOrthantRegularizedIntegral_genPoly]
      ring
  | zero =>
    refine ⟨0, fun S => zero_mem _, fun x => ?_⟩
    simp [coneIntegral]
  | add f g hf hg ihf ihg =>
    obtain ⟨Q₁, hQ₁, h₁⟩ := ihf
    obtain ⟨Q₂, hQ₂, h₂⟩ := ihg
    refine ⟨Q₁ + Q₂, fun S => add_mem (hQ₁ S) (hQ₂ S), fun x => ?_⟩
    rw [coneIntegral_add μ hbdd lam (continuous_of_mem_pol hf) (continuous_of_mem_pol hg), h₁, h₂,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Pi.add_apply]
    ring
  | smul c f hf ih =>
    obtain ⟨Q, hQ, h⟩ := ih
    refine ⟨c • Q, fun S => Submodule.smul_mem _ c (hQ S), fun x => ?_⟩
    rw [coneIntegral_smul, h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- **Nondegenerate exponents.** If `λ` is nonzero on every cone direction, `coneIntegral λ p` is a
polynomial exponential function with exponents `λ ∘ conePoint S`. -/
theorem coneIntegral_isPolyExpWithin_of_ne_zero
    (hb : ∀ S : Finset ι, Function.Bijective (mixed a w S)) (μ : Measure E) [μ.IsAddHaarMeasure]
    (hbdd : ∀ x : ι → ℝ, ∃ R : ℝ, ∀ h, gammaProd a w h x ≠ 0 → ‖h‖ ≤ R)
    (ν : E →ₗ[ℝ] ℝ) (hν : ∀ S i, 0 < ν (coneEquiv hb S (bvec i)))
    (lam : E →ₗ[ℝ] ℂ) (hlam : ∀ S i, lam (coneEquiv hb S (bvec i)) ≠ 0) {d : ℕ} {p : E → ℂ}
    (hp : p ∈ polynomialFunctions E d) :
    IsPolyExpWithin (Set.range fun S : Finset ι => lam ∘ₗ conePoint hb S)
      (2 ^ Fintype.card ι * (d + 1)) (coneIntegral μ a w lam p) := by
  obtain ⟨Q, hQ, hform⟩ := exists_coneForm hb μ hbdd ν hν lam hlam hp
  have h := isPolyExpWithin_of_fintype_sum (fun S : Finset ι => lam ∘ₗ conePoint hb S) d Q hQ
    (f := coneIntegral μ a w lam p) fun x => by rw [hform x]; rfl
  rwa [Fintype.card_finset] at h

end ConeIntegral

section Main

open Langlands.Analysis.PolyExpLimit (pol_mono const_mem_pol form_mem_pol mul_mem_pol)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E]
variable {a w : ι → E →ₗ[ℝ] ℝ}

omit [Fintype ι] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The vertex `conePoint S x` is the point with mixed coordinates `vertexCoord S x`. -/
theorem mixed_conePoint (hb : ∀ S : Finset ι, Function.Bijective (mixed a w S)) (S : Finset ι)
    (x : ι → ℝ) : mixed a w S (conePoint hb S x) = vertexCoord S x := by
  simpa using mixed_conePoint_add_coneEquiv hb S x 0

omit [Fintype ι] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem mixed_coneEquiv (hb : ∀ S : Finset ι, Function.Bijective (mixed a w S)) (S : Finset ι)
    (c : ι → ℝ) : mixed a w S (coneEquiv hb S c) = -c := by
  simpa using mixed_conePoint_add_coneEquiv hb S 0 c

/-- **Polynomial exponential cone integrals.** Let `E` be a finite-dimensional real space with an
additive Haar measure `μ`, and `a_i, w_i` (`i ∈ ι`) real linear forms on `E` such that for every
`S ⊆ ι` the mixed coordinates `h ↦ (a_i(h))_{i ∈ S} ⊔ (w_i(h))_{i ∉ S}` form a linear isomorphism
`E ≅ ℝ^ι`. Assume the support of `h ↦ Γ(h, x) = ∏_i ([a_i(h) > 0] − [w_i(h) > x_i])` is bounded
for every `x`, and that some linear form `ν` is negative at every point whose mixed coordinates
form a standard basis vector. Then for every polynomial function `p` of degree at most `d` and
every real-linear `λ : E → ℂ`, the function `x ↦ ∫_E e^{λ(h)} p(h) Γ(h, x) dμ(h)` lies in
`PE_{≤ 2^{|ι|}(d+1)}` with exponents among the `λ ∘ conePoint S`, where `conePoint S x` is the
point with mixed coordinates `0` on `S` and `x_i` off `S`. -/
theorem coneIntegral_isPolyExpWithin (hb : ∀ S : Finset ι, Function.Bijective (mixed a w S))
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (hbdd : ∀ x : ι → ℝ, ∃ R : ℝ, ∀ h, gammaProd a w h x ≠ 0 → ‖h‖ ≤ R)
    (ν : E →ₗ[ℝ] ℝ) (hν : ∀ S i h, mixed a w S h = bvec i → ν h < 0)
    {d : ℕ} {p : E → ℂ} (hp : p ∈ polynomialFunctions E d) (lam : E →ₗ[ℝ] ℂ) :
    IsPolyExpWithin (Set.range fun S : Finset ι => lam ∘ₗ conePoint hb S)
      (2 ^ Fintype.card ι * (d + 1)) (coneIntegral μ a w lam p) := by
  have hν₀ : ∀ S i, 0 < ν (coneEquiv hb S (bvec i)) := by
    intro S i
    have h := hν S i (-(coneEquiv hb S (bvec i))) (by rw [map_neg, mixed_coneEquiv, neg_neg])
    rw [map_neg] at h
    linarith
  set ν' : E →ₗ[ℝ] ℂ := Complex.ofRealCLM.toLinearMap ∘ₗ ν with hν'
  have happ : ∀ (t : ℂ) (h : E), (lam + t • ν') h = lam h + t * (ν h : ℂ) := fun t h => by
    simp [ν', smul_eq_mul]
  have hpc : Continuous p := continuous_of_mem_pol hp
  -- the perturbed exponents `λ + s ν'` are nondegenerate for `s = 1/(n+1)`, `n` large
  have hgood : ∀ᶠ n : ℕ in atTop, ∀ S i,
      (lam + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • ν') (coneEquiv hb S (bvec i)) ≠ 0 := by
    rw [eventually_all]
    intro S
    rw [eventually_all]
    intro i
    rw [← Nat.cofinite_eq_atTop]
    refine Filter.eventually_cofinite.mpr (Set.Subsingleton.finite fun n hn k hk => ?_)
    have hn' : (lam + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • ν') (coneEquiv hb S (bvec i)) = 0 :=
      not_not.mp hn
    have hk' : (lam + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) • ν') (coneEquiv hb S (bvec i)) = 0 :=
      not_not.mp hk
    rw [happ] at hn' hk'
    have h1 : ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) = ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) :=
      mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (hν₀ S i).ne')
        (by linear_combination hn' - hk')
    have h2 : 1 / ((n : ℝ) + 1) = 1 / ((k : ℝ) + 1) := Complex.ofReal_injective h1
    rw [div_eq_div_iff (by positivity) (by positivity)] at h2
    have h3 : (n : ℝ) = k := by linarith
    exact_mod_cast h3
  -- compact exponent sets shrinking to the exponents `λ ∘ conePoint S`
  set A : ℕ → Set ((ι → ℝ) →ₗ[ℝ] ℂ) := fun m => ⋃ S : Finset ι,
    (fun s : ℝ => (lam + (s : ℂ) • ν') ∘ₗ conePoint hb S) '' Icc 0 (1 / ((m : ℝ) + 1)) with hAdef
  have hAc : ∀ m, IsCompact (LinearMap.toContinuousLinearMap '' A m) := by
    intro m
    simp only [hAdef, Set.image_iUnion, Set.image_image]
    refine isCompact_iUnion fun S => isCompact_Icc.image ?_
    have hfun : (fun s : ℝ => LinearMap.toContinuousLinearMap
        ((lam + (s : ℂ) • ν') ∘ₗ conePoint hb S)) = fun s =>
          LinearMap.toContinuousLinearMap (lam ∘ₗ conePoint hb S) +
            s • LinearMap.toContinuousLinearMap (ν' ∘ₗ conePoint hb S) := by
      funext s
      rw [← map_smul, ← map_add]
      congr 1
    rw [hfun]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hA : ∀ m : ℕ, IsPolyExpWithin (A m) (2 ^ Fintype.card ι * (d + 1))
      (coneIntegral μ a w lam p) := by
    intro m
    obtain ⟨N, hN⟩ := (hgood.and (eventually_ge_atTop m)).exists_forall_of_atTop
    set f : ℕ → (ι → ℝ) → ℂ := fun n =>
      coneIntegral μ a w (lam + ((1 / (((n + N : ℕ) : ℝ) + 1) : ℝ) : ℂ) • ν') p with hfdef
    have hf : ∀ n, IsPolyExpWithin (A m) (2 ^ Fintype.card ι * (d + 1)) (f n) := by
      intro n
      have hn := hN (n + N) (Nat.le_add_left N n)
      refine (coneIntegral_isPolyExpWithin_of_ne_zero hb μ hbdd ν hν₀ _ hn.1 hp).mono_exponents ?_
      rintro κ ⟨S, rfl⟩
      refine Set.mem_iUnion.mpr ⟨S, 1 / (((n + N : ℕ) : ℝ) + 1), ⟨by positivity, ?_⟩, rfl⟩
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (m : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast hn.2
      linarith
    have hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (coneIntegral μ a w lam p x)) := by
      intro x
      have hc := (hasDerivAt_coneIntegral μ hbdd hpc lam ν' x 0).continuousAt
      have hs : Tendsto (fun n : ℕ => ((1 / (((n + N : ℕ) : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
        have h00 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h0 := h00.comp (tendsto_add_atTop_nat N)
        have h1 := (Complex.continuous_ofReal.tendsto 0).comp h0
        simpa [Function.comp_def] using h1
      have h2 := hc.tendsto.comp hs
      simpa [hfdef, Function.comp_def] using h2
    obtain ⟨G, hG, -, hGeq⟩ := polynomialExponentialLimit (ι → ℝ) (A m) (hAc m) _ f hf univ
      isOpen_univ univ_nonempty _ fun x _ => hlim x
    have hfG : coneIntegral μ a w lam p = G := funext fun x => hGeq x (mem_univ x)
    rwa [hfG]
  refine (IsPolyExpWithin.iInter hA).mono_exponents ?_
  intro κ hκ
  rw [Set.mem_iInter] at hκ
  have key : ∀ S : Finset ι, (∀ m : ℕ, ∃ s ∈ Icc (0 : ℝ) (1 / ((m : ℝ) + 1)),
      (lam + (s : ℂ) • ν') ∘ₗ conePoint hb S = κ) → lam ∘ₗ conePoint hb S = κ := by
    intro S hS
    choose s hs hsκ using hS
    refine LinearMap.ext fun x => ?_
    have hs0 : Tendsto s atTop (𝓝 0) :=
      squeeze_zero (fun m => (hs m).1) (fun m => (hs m).2) tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun m => lam (conePoint hb S x) + (s m : ℂ) * (ν (conePoint hb S x) : ℂ))
        atTop (𝓝 (lam (conePoint hb S x))) := by
      have h1 := (((Complex.continuous_ofReal.tendsto 0).comp hs0).mul_const
        (ν (conePoint hb S x) : ℂ)).const_add (lam (conePoint hb S x))
      simpa [Function.comp_def] using h1
    have hconst : ∀ m, κ x = lam (conePoint hb S x) + (s m : ℂ) * (ν (conePoint hb S x) : ℂ) := by
      intro m
      rw [← hsκ m, LinearMap.comp_apply, happ]
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr hconst)
  by_cases hex : ∃ S : Finset ι, ∀ m : ℕ, ∃ s ∈ Icc (0 : ℝ) (1 / ((m : ℝ) + 1)),
      (lam + (s : ℂ) • ν') ∘ₗ conePoint hb S = κ
  · obtain ⟨S, hS⟩ := hex
    exact ⟨S, key S hS⟩
  · exfalso
    simp only [not_exists, not_forall] at hex
    choose mS hmS using hex
    obtain ⟨S, s, ⟨hs0, hs1⟩, hsκ⟩ := Set.mem_iUnion.mp (hκ (Finset.univ.sup mS))
    refine hmS S s ⟨⟨hs0, hs1.trans (one_div_le_one_div_of_le (by positivity) ?_)⟩, hsκ⟩
    have : (mS S : ℝ) ≤ (Finset.univ.sup mS : ℕ) := by
      exact_mod_cast Finset.le_sup (f := mS) (Finset.mem_univ S)
    linarith

end Main

end Langlands.Analysis.ConeIntegral
