import Langlands.Global.Hecke.HeckeTrivialTwist
import Langlands.Global.Hecke.MixedSpaceTorus
import Langlands.Global.Hecke.ConeMellinPoles

/-!
# The residue of the class theta Mellin transform at the possible pole of `Ĩ`

Let `χ` be a Hecke character of a number field `K` with archimedean presentations `dR`, `dC`,
mixed-space character `χV = mixedChar dR dC`, and
`e = ∑_{v real} t_v + 2 ∑_{v complex} u_v` the total exponent of the presentations
(`scalingExponent`), so that `χV (r • x) = r ^ e χV x` for `r > 0`. Let `n = [K : ℚ]`, the real
dimension of the mixed space.

At the unique point `s₀` with `e + n s₀ = 0` the function `Ĩ` of
`Langlands.Global.Hecke.ConeMellin` has at most a simple pole, with residue
`J(s₀) / (n log 2)`, where `J(s₀) = ∫_{piece 0} χV(x) N(x)^(s₀ - 1) dx` is the first-shell
integral (module `Langlands.Global.Hecke.ConeMellinPoles`). In the Mellin transform of the class
theta series of `χ` the term `Ĩ(s)` comes from the primal constant term and is multiplied by
`-A_C`, where `A_C = a_C(0) F(0)` (`a_C = thetaCoeff χ (classRepresentative C)`,
`F = gaussF`). The residue at `s₀` of the class sum
`∑_C classFactor χ (classRepresentative C) s · M_C(s)` is therefore `-R / (n log 2)`, with
residue numerator `R = (∑_C classFactor χ (classRepresentative C) s₀ · a_C(0)) · F(0) · J(s₀)`.
This module proves (`residue_ne_zero_iff`) that `R ≠ 0` if and only if the idele character
`χ ‖·‖^{s₀}` is trivial.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open Module
open scoped NumberField NNReal Classical Pointwise

namespace Langlands.Global.HeckePoles

open Langlands.LocalFactor.PadicAbelian Langlands.Global.CompletionPadic
open Langlands.ClassFieldTheory.Global Langlands.Global.HeckeDivisor
open Langlands.Global.HeckeTheta Langlands.LocalFactor.Archimedean
open Langlands.Global.HeckeFunctionalEquation
open Langlands.Global.HeckeAssembly (mixedChar gaussF)

universe u

variable {K : Type u} [Field K] [NumberField K]

/-! ### The constant theta coefficient -/

/-- At a place where `χ` is ramified, the theta factor at `0` vanishes. -/
theorem thetaFactor_zero_eq_zero (χ : HeckeCharacter K) (d : FinitePlaceDivisor K)
    {v : FinitePlace K}
    (hv : (topologicalData v).multiplicativeConductor (χ.finiteComponent v) ≠ 0) :
    thetaFactor χ d 0 v = 0 := by
  rw [thetaFactor, map_zero, zero_mul,
    show eulerTest (topologicalData v) (χ.finiteComponent v) 0 =
      (eulerTest (topologicalData v) (χ.finiteComponent v) : FiniteCompletion K v → ℂ) 0 from rfl,
    eulerTest_coe]
  simp only [hv, ↓reduceIte]
  rw [Set.indicator_of_notMem]
  exact fun h => h.1 rfl

/-- At a place where `χ` is unramified, the theta factor at `0` is `1`. -/
theorem thetaFactor_zero_eq_one (χ : HeckeCharacter K) (d : FinitePlaceDivisor K)
    {v : FinitePlace K}
    (hv : (topologicalData v).multiplicativeConductor (χ.finiteComponent v) = 0) :
    thetaFactor χ d 0 v = 1 := by
  rw [thetaFactor, map_zero, zero_mul]
  exact eulerTest_eq_one_of_mem _ _ hv (AddSubgroup.zero_mem _)

/-- If `χ` is unramified at every finite place, the constant theta coefficient is `1`. -/
theorem thetaCoeff_zero_of_unramified (χ : HeckeCharacter K) (d : FinitePlaceDivisor K)
    (hun : ∀ v, (topologicalData v).multiplicativeConductor (χ.finiteComponent v) = 0) :
    thetaCoeff χ d 0 = 1 := by
  rw [thetaCoeff]
  exact finprod_eq_one_of_forall_eq_one fun v => thetaFactor_zero_eq_one χ d (hun v)

/-- If `χ` is ramified at some finite place, the constant theta coefficient is `0`. -/
theorem thetaCoeff_zero_of_ramified (χ : HeckeCharacter K) (d : FinitePlaceDivisor K)
    {v : FinitePlace K}
    (hv : (topologicalData v).multiplicativeConductor (χ.finiteComponent v) ≠ 0) :
    thetaCoeff χ d 0 = 0 := by
  rw [thetaCoeff]
  exact finprod_eq_zero _ v (thetaFactor_zero_eq_zero χ d hv) (mulSupport_thetaFactor_finite χ d 0)

/-! ### The class factor as a character of the divisor group -/

/-- The class factor is multiplicative in the divisor. -/
theorem classFactor_add (χ : HeckeCharacter K) (d e : FinitePlaceDivisor K) (s : ℂ) :
    classFactor χ (d + e) s = classFactor χ d s * classFactor χ e s := by
  set S := d.support ∪ e.support with hS
  have hfac : ∀ f : FinitePlaceDivisor K, f.support ⊆ S → classFactor χ f s =
      ∏ v ∈ S, ((χ.finiteComponent v (uniformizerUnit (topologicalData v)) : ℂ) *
        spectralVariable (topologicalData v) s) ^ f v := fun f hf => by
    rw [classFactor]
    exact Finset.prod_subset hf (fun v _ hv => by
      rw [Finsupp.notMem_support_iff.mp hv, zpow_zero])
  rw [hfac (d + e) Finsupp.support_add, hfac d Finset.subset_union_left,
    hfac e Finset.subset_union_right, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finsupp.add_apply, zpow_add₀ (mul_ne_zero (Units.ne_zero _)
    (spectralVariable_ne_zero _ s))]

theorem classFactor_zero (χ : HeckeCharacter K) (s : ℂ) : classFactor χ 0 s = 1 := by
  simp [classFactor]

/-! ### The archimedean character -/

/-- The total exponent `∑_{v real} t_v + 2 ∑_{v complex} u_v` of the archimedean
presentations. -/
def scalingExponent (dR : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
    (dC : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData) : ℂ :=
  ∑ v, (dR v).exponent + 2 * ∑ v, (dC v).exponent

section Archimedean

variable (dR : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
    (dC : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData)

/-- Homogeneity of the archimedean character: `χV (r • x) = r ^ e χV x` for `r > 0`. -/
theorem mixedChar_smul {r : ℝ} (hr : 0 < r) (x : mixedSpace K) :
    mixedChar dR dC (r • x) =
      Complex.exp (Real.log r * scalingExponent dR dC) * mixedChar dR dC x := by
  have h1 : r • x = (r • (1 : mixedSpace K)) * x := (smul_one_mul r x).symm
  rw [h1, HeckeAssembly.mixedChar, Hecke.mixedCharFun_mul]
  congr 1
  have hR : ∀ v : {v : InfinitePlace K // v.IsReal},
      Hecke.realCharFun ((dR v).parity) ((dR v).exponent) r =
        Complex.exp (Real.log r * (dR v).exponent) := fun v => by
    rw [Hecke.realCharFun, abs_of_pos hr, div_self hr.ne', Complex.ofReal_one, one_pow, one_mul,
      Hecke.DyadicCone.ofReal_cpow_eq_exp hr]
  have hC : ∀ v : {v : InfinitePlace K // v.IsComplex},
      Hecke.complexCharFun ((dC v).weight) ((dC v).exponent) (r : ℂ) =
        Complex.exp (Real.log r * (2 * (dC v).exponent)) := fun v => by
    rw [Hecke.complexCharFun, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      div_self (Complex.ofReal_ne_zero.mpr hr.ne'), one_zpow, one_mul,
      Hecke.DyadicCone.ofReal_cpow_eq_exp hr]
  simp only [Hecke.mixedCharFun, Prod.smul_fst, Prod.smul_snd, Prod.fst_one, Prod.snd_one,
    Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Complex.real_smul, hR, hC,
    ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  rw [scalingExponent, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

theorem norm_eq_one_of_forall {y : mixedSpace K} (h1 : ∀ v, ‖y.1 v‖ = 1)
    (h2 : ∀ v, ‖y.2 v‖ = 1) : mixedEmbedding.norm y = 1 := by
  rw [mixedEmbedding.norm_apply]
  refine Finset.prod_eq_one fun w _ => ?_
  obtain hw | hw := w.isReal_or_isComplex
  · rw [normAtPlace_apply_of_isReal hw, h1, one_pow]
  · rw [normAtPlace_apply_of_isComplex hw, h2, one_pow]

/-- If `χV y N(y)^s = 1` for every `y` of nonzero norm, every real parity is `0`. -/
theorem parity_eq_zero {s : ℂ}
    (hV : ∀ y : mixedSpace K, mixedEmbedding.norm y ≠ 0 →
      mixedChar dR dC y * ((mixedEmbedding.norm y : ℝ) : ℂ) ^ s = 1)
    (v₀ : {v : InfinitePlace K // v.IsReal}) : (dR v₀).parity = 0 := by
  set y : mixedSpace K := (fun v => if v = v₀ then -1 else 1, fun _ => 1) with hy
  have hN : mixedEmbedding.norm y = 1 := norm_eq_one_of_forall
    (fun v => by by_cases h : v = v₀ <;> simp [y, h]) (fun v => by simp [y])
  have h := hV y (by rw [hN]; exact one_ne_zero)
  rw [hN, Complex.ofReal_one, Complex.one_cpow, mul_one] at h
  have hχ : mixedChar dR dC y = (-1 : ℂ) ^ ((dR v₀).parity : ℕ) := by
    simp only [HeckeAssembly.mixedChar, Hecke.mixedCharFun, y, apply_ite, Hecke.realCharFun_one,
      Hecke.complexCharFun_one, Finset.prod_ite_eq', Finset.mem_univ, ite_true,
      Finset.prod_const_one, mul_one]
    simp [Hecke.realCharFun]
  rw [hχ] at h
  by_contra hp
  have hne : ((dR v₀).parity : ℕ) ≠ 0 := fun h0 => hp (Fin.ext h0)
  have h1 : ((dR v₀).parity : ℕ) = 1 := by have := ((dR v₀).parity).isLt; omega
  rw [h1, pow_one] at h
  norm_num at h

/-- If `χV y N(y)^s = 1` for every `y` of nonzero norm, every complex weight is `0`. -/
theorem weight_eq_zero {s : ℂ}
    (hV : ∀ y : mixedSpace K, mixedEmbedding.norm y ≠ 0 →
      mixedChar dR dC y * ((mixedEmbedding.norm y : ℝ) : ℂ) ^ s = 1)
    (v₀ : {v : InfinitePlace K // v.IsComplex}) : (dC v₀).weight = 0 := by
  by_contra hN0
  set N := (dC v₀).weight with hN_def
  set z : ℂ := Complex.exp (((Real.pi / N : ℝ) : ℂ) * Complex.I) with hz
  have hz1 : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hzN : z ^ N = -1 := by
    rw [hz, ← Complex.exp_int_mul]
    have : (N : ℂ) * (((Real.pi / N : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I := by
      have hN' : (N : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hN0
      push_cast
      field_simp
    rw [this, Complex.exp_pi_mul_I]
  set y : mixedSpace K := (fun _ => 1, fun v => if v = v₀ then z else 1) with hy
  have hN : mixedEmbedding.norm y = 1 := norm_eq_one_of_forall (fun v => by simp [y])
    (fun v => by by_cases h : v = v₀ <;> simp [y, h, hz1])
  have h := hV y (by rw [hN]; exact one_ne_zero)
  rw [hN, Complex.ofReal_one, Complex.one_cpow, mul_one] at h
  have hχ : mixedChar dR dC y = z ^ N := by
    simp only [HeckeAssembly.mixedChar, Hecke.mixedCharFun, y, apply_ite, Hecke.realCharFun_one,
      Hecke.complexCharFun_one, Finset.prod_ite_eq', Finset.mem_univ, ite_true,
      Finset.prod_const_one, one_mul]
    rw [Hecke.complexCharFun, hz1, Complex.ofReal_one, div_one, Complex.one_cpow, mul_one]
  rw [hχ, hzN] at h
  norm_num at h

/-- If `χV y N(y)^s = 1` for every `y` of nonzero norm, the Gaussian of the presentations takes
the value `1` at the origin. -/
theorem gaussF_zero_eq_one (aR : {v : InfinitePlace K // v.IsReal} → ℝˣ)
    (aC : {v : InfinitePlace K // v.IsComplex} → ℂˣ) {s : ℂ}
    (hV : ∀ y : mixedSpace K, mixedEmbedding.norm y ≠ 0 →
      mixedChar dR dC y * ((mixedEmbedding.norm y : ℝ) : ℂ) ^ s = 1) :
    gaussF aR aC dR dC 0 = 1 := by
  have hp := parity_eq_zero dR dC hV
  have hw := weight_eq_zero dR dC hV
  simp [HeckeAssembly.gaussF, Hecke.mixedGaussian, Hecke.realGaussian, Hecke.complexGaussian,
    hp, hw]

/-- If `χV = 1` on the elements of norm one and `e + n s = 0`, then `χV y N(y)^s = 1` for every
`y` of nonzero norm. -/
theorem mixedChar_mul_cpow_eq_one
    (hV1 : ∀ t : mixedSpace K, mixedEmbedding.norm t = 1 → mixedChar dR dC t = 1) {s : ℂ}
    (he : scalingExponent dR dC + finrank ℝ (mixedSpace K) * s = 0)
    (y : mixedSpace K) (hy : mixedEmbedding.norm y ≠ 0) :
    mixedChar dR dC y * ((mixedEmbedding.norm y : ℝ) : ℂ) ^ s = 1 := by
  set n := finrank ℝ (mixedSpace K) with hn_def
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hNpos : 0 < mixedEmbedding.norm y :=
    lt_of_le_of_ne (mixedEmbedding.norm_nonneg y) (Ne.symm hy)
  set r : ℝ := mixedEmbedding.norm y ^ ((n : ℝ)⁻¹) with hr_def
  have hr : 0 < r := Real.rpow_pos_of_pos hNpos _
  have hrn : r ^ n = mixedEmbedding.norm y := by
    rw [hr_def, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, inv_mul_cancel₀ hn0, Real.rpow_one]
  set t : mixedSpace K := r⁻¹ • y with ht_def
  have ht : mixedEmbedding.norm t = 1 := by
    rw [ht_def, mixedEmbedding.norm_smul, ← mixedEmbedding.finrank, ← hn_def,
      abs_of_pos (inv_pos.mpr hr), inv_pow, hrn, inv_mul_cancel₀ hy]
  have hyt : y = r • t := by rw [ht_def, smul_inv_smul₀ hr.ne']
  rw [hyt, mixedChar_smul dR dC hr, hV1 t ht, mul_one, ← hyt, ← hrn,
    Hecke.DyadicCone.ofReal_cpow_eq_exp (pow_pos hr n), Real.log_pow, ← Complex.exp_add]
  have : (Real.log r : ℂ) * scalingExponent dR dC + ((n * Real.log r : ℝ) : ℂ) * s =
      Real.log r * (scalingExponent dR dC + n * s) := by push_cast; ring
  rw [this, he, mul_zero, Complex.exp_zero]

/-- If `χV y N(y)^s = 1` for every `y` of nonzero norm, then `e + n s = 0`. -/
theorem scalingExponent_add_eq_zero {s : ℂ}
    (hV : ∀ y : mixedSpace K, mixedEmbedding.norm y ≠ 0 →
      mixedChar dR dC y * ((mixedEmbedding.norm y : ℝ) : ℂ) ^ s = 1) :
    scalingExponent dR dC + finrank ℝ (mixedSpace K) * s = 0 := by
  set n := finrank ℝ (mixedSpace K) with hn_def
  set c := scalingExponent dR dC + n * s with hc
  have hexp : ∀ x : ℝ, Complex.exp ((x : ℂ) * c) = 1 := fun x => by
    have hr : 0 < Real.exp x := Real.exp_pos x
    have hN : mixedEmbedding.norm (Real.exp x • (1 : mixedSpace K)) = Real.exp x ^ n := by
      rw [mixedEmbedding.norm_smul, map_one, mul_one, abs_of_pos hr, hn_def,
        mixedEmbedding.finrank]
    have h := hV (Real.exp x • (1 : mixedSpace K)) (by rw [hN]; positivity)
    rw [mixedChar_smul dR dC hr, hN, Real.log_exp, Hecke.DyadicCone.ofReal_cpow_eq_exp
      (pow_pos hr n), Real.log_pow, Real.log_exp] at h
    have h1 : mixedChar dR dC (1 : mixedSpace K) = 1 := Hecke.mixedCharFun_one _ _ _ _
    rw [h1, mul_one, ← Complex.exp_add] at h
    rw [← h]
    congr 1
    rw [hc]
    push_cast
    ring
  have hd : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * c)) (c * Complex.exp ((0 : ℝ) * c))
      0 := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const c).cexp
    simpa [mul_comm] using this
  have hd' : HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * c)) 0 0 := by
    have : (fun x : ℝ => Complex.exp ((x : ℂ) * c)) = fun _ => 1 := funext hexp
    rw [this]
    exact hasDerivAt_const _ _
  have := hd.unique hd'
  simpa using this

end Archimedean

/-! ### Global characters -/

section Global

variable (χ : HeckeCharacter K)
    (dR : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
    (hR : ∀ v, IsRealCharacterPresentation v.2 (χ.infiniteComponent v.1) (dR v))
    (dC : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData)
    (hC : ∀ v, IsComplexCharacterPresentation v.2 (χ.infiniteComponent v.1) (dC v))

include hR hC

/-- If `χ` is unramified at every finite place, `χV` is trivial on the global units. -/
theorem mixedChar_units
    (hun : ∀ v, (topologicalData v).multiplicativeConductor (χ.finiteComponent v) = 0)
    (u : (𝓞 K)ˣ) : mixedChar dR dC (mixedEmbedding K (u : K)) = 1 := by
  set a : Kˣ := Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u with ha
  have h := finprod_finiteComponent_localUnit χ dR hR dC hC a
  have h1 : ∀ v, (χ.finiteComponent v (localUnit v a) : ℂ) = 1 := fun v => by
    have hord : (topologicalData v).ord (localUnit v a : FiniteCompletion K v) = 0 := by
      rw [ord_localUnit, ha, principalDivisor_units_map]
      rfl
    rw [character_eq_one_of_conductor_eq_zero _ _ (hun v) _ hord, Units.val_one]
  rw [finprod_eq_one_of_forall_eq_one h1] at h
  exact inv_eq_one.mp h.symm

/-- If `χ` is unramified and `χV y N(y)^s = 1` for every `y` of nonzero norm, the class factor
is `1` on principal divisors. -/
theorem classFactor_principalDivisor
    (hun : ∀ v, (topologicalData v).multiplicativeConductor (χ.finiteComponent v) = 0) {s : ℂ}
    (hV : ∀ y : mixedSpace K, mixedEmbedding.norm y ≠ 0 →
      mixedChar dR dC y * ((mixedEmbedding.norm y : ℝ) : ℂ) ^ s = 1) (a : Kˣ) :
    classFactor χ (principalDivisor a) s = 1 := by
  obtain ⟨S, hpd, hS1⟩ := exists_finset_finiteComponent_localUnit_eq_one χ a
  have hprod := finprod_finiteComponent_localUnit χ dR hR dC hC a
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) (fun v hv => by
    by_contra hvS
    exact hv (by dsimp only; rw [hS1 v hvS, Units.val_one]))] at hprod
  have hloc : ∀ v, (χ.finiteComponent v (localUnit v a) : ℂ) =
      (χ.finiteComponent v (uniformizerUnit (topologicalData v)) : ℂ) ^ principalDivisor a v :=
    fun v => by rw [finiteComponent_eq_zpow χ v (hun v), ord_localUnit]
  have hnorm := mixedNorm_cpow_eq_prod a s S hpd
  have hcf : classFactor χ (principalDivisor a) s = ∏ v ∈ S,
      ((χ.finiteComponent v (uniformizerUnit (topologicalData v)) : ℂ) *
        spectralVariable (topologicalData v) s) ^ principalDivisor a v := by
    rw [classFactor]
    exact Finset.prod_subset hpd (fun v _ hv => by
      rw [Finsupp.notMem_support_iff.mp hv, zpow_zero])
  simp_rw [hloc] at hprod
  rw [hcf]
  simp_rw [mul_zpow]
  rw [Finset.prod_mul_distrib, hprod, ← hnorm]
  have hN := (Hecke.norm_mixedEmbedding_units_pos a).ne'
  have h := hV _ hN
  rw [Complex.cpow_neg, ← mul_inv, inv_eq_one]
  exact h

/-- Under the hypotheses of `classFactor_principalDivisor`, the class factor depends only on the
ideal class of the divisor. -/
theorem classFactor_eq_of_divisorClass_eq
    (hun : ∀ v, (topologicalData v).multiplicativeConductor (χ.finiteComponent v) = 0) {s : ℂ}
    (hV : ∀ y : mixedSpace K, mixedEmbedding.norm y ≠ 0 →
      mixedChar dR dC y * ((mixedEmbedding.norm y : ℝ) : ℂ) ^ s = 1)
    {d e : FinitePlaceDivisor K} (h : divisorClass d = divisorClass e) :
    classFactor χ d s = classFactor χ e s := by
  obtain ⟨a, ha⟩ := (mem_principalDivisors (d - e)).mp ((sub_mem_principalDivisors_iff d e).mpr h)
  have hde : d = (d - e) + e := (sub_add_cancel d e).symm
  rw [hde, classFactor_add, ← ha, classFactor_principalDivisor χ dR hR dC hC hun hV, one_mul]

/-- **Orthogonality.** Under the hypotheses of `classFactor_principalDivisor`, if the class
factors of the class representatives have nonzero sum, every class factor is `1`. -/
theorem classFactor_eq_one_of_sum_ne_zero
    (hun : ∀ v, (topologicalData v).multiplicativeConductor (χ.finiteComponent v) = 0) {s : ℂ}
    (hV : ∀ y : mixedSpace K, mixedEmbedding.norm y ≠ 0 →
      mixedChar dR dC y * ((mixedEmbedding.norm y : ℝ) : ℂ) ^ s = 1)
    (hsum : ∑ C : ClassGroup (𝓞 K), classFactor χ (classRepresentative C) s ≠ 0)
    (d : FinitePlaceDivisor K) : classFactor χ d s = 1 := by
  have hcls : ∀ {d e : FinitePlaceDivisor K}, divisorClass d = divisorClass e →
      classFactor χ d s = classFactor χ e s := fun h =>
    classFactor_eq_of_divisorClass_eq χ dR hR dC hC hun hV h
  let φ : ClassGroup (𝓞 K) →* ℂ :=
    { toFun := fun C => classFactor χ (classRepresentative C) s
      map_one' := by
        rw [hcls (e := 0) (by rw [divisorClass_classRepresentative, divisorClass_zero]),
          classFactor_zero]
      map_mul' := fun C D => by
        rw [hcls (e := classRepresentative C + classRepresentative D)
          (by rw [divisorClass_classRepresentative, divisorClass_add,
            divisorClass_classRepresentative, divisorClass_classRepresentative]),
          classFactor_add] }
  have hφ : φ = 1 := by
    by_contra hne
    exact hsum (sum_hom_units_eq_zero φ hne)
  have h1 : φ (divisorClass d) = 1 := by rw [hφ, MonoidHom.one_apply]
  rw [hcls (e := classRepresentative (divisorClass d))
    (divisorClass_classRepresentative _).symm]
  exact h1

end Global

/-! ### The first-shell integral -/

section Shell

/-- The first dyadic shell of the fundamental cone has positive volume. -/
theorem volume_piece_zero_pos :
    0 < volume ((Hecke.fundamentalDyadicCone (K := K)).piece 0) := by
  set D := Hecke.fundamentalDyadicCone (K := K) with hD
  rw [pos_iff_ne_zero]
  intro h0
  have hj : ∀ j : ℕ, volume (D.piece (-(j : ℤ))) = 0 := fun j => by
    have hset : D.piece (-(j : ℤ)) = ((2 : ℝ) ^ (-(j : ℤ))) • D.piece 0 := by
      ext y
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ (zpow_ne_zero _ two_ne_zero), ← zpow_neg, neg_neg]
      have := D.zpow_smul_mem_piece_iff (j : ℤ) (-(j : ℤ)) y
      rw [neg_add_cancel] at this
      exact this.symm
    rw [hset, Measure.addHaar_smul, h0, mul_zero]
  have hlow : volume D.lower = 0 := by
    rw [D.lower_eq_iUnion]
    exact measure_iUnion_null hj
  have hpos : 0 < volume (fundamentalCone.normLeOne K) := by
    rw [fundamentalCone.volume_normLeOne]
    refine ENNReal.mul_pos (ENNReal.mul_pos (pow_ne_zero _ two_ne_zero) ?_).ne' ?_
    · exact pow_ne_zero _ (by simpa using NNReal.pi_ne_zero)
    · exact (ENNReal.ofReal_pos.mpr (Units.regulator_pos K)).ne'
  have hDl : D.lower = fundamentalCone.normLeOne K := rfl
  rw [hDl] at hlow
  exact hpos.ne' hlow

variable (dR : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
    (dC : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData)

/-- If `χV y N(y)^s = 1` for every `y` of nonzero norm, the first-shell integral `J(s)` of theta
data with weight `χV` is nonzero. -/
theorem J_ne_zero (T : (Hecke.fundamentalDyadicCone (K := K)).ThetaData volume)
    (hTχ : T.χ = mixedChar dR dC) {s : ℂ}
    (hV : ∀ y : mixedSpace K, mixedEmbedding.norm y ≠ 0 →
      mixedChar dR dC y * ((mixedEmbedding.norm y : ℝ) : ℂ) ^ s = 1) :
    T.J s ≠ 0 := by
  have hP := (Hecke.fundamentalDyadicCone (K := K)).measurableSet_piece 0
  have hsub : (Hecke.fundamentalDyadicCone (K := K)).piece 0 ⊆
      (Hecke.fundamentalDyadicCone (K := K)).lower := fun x hx =>
    ⟨hx.1, ((Hecke.fundamentalDyadicCone (K := K)).level_nonpos_iff hx.1).mp hx.2.le⟩
  have hfin : volume ((Hecke.fundamentalDyadicCone (K := K)).piece 0) ≠ ⊤ :=
    ((measure_mono hsub).trans_lt Hecke.volume_lower_lt_top).ne
  have heq : Set.EqOn (fun x => T.χ x * ((Hecke.fundamentalDyadicCone (K := K)).N x : ℂ) ^ (s - 1))
      (fun x => (((mixedEmbedding.norm x)⁻¹ : ℝ) : ℂ))
      ((Hecke.fundamentalDyadicCone (K := K)).piece 0) := fun x hx => by
    have hNpos : 0 < mixedEmbedding.norm x := (Hecke.fundamentalDyadicCone (K := K)).pos x hx.1
    have hN0 : ((mixedEmbedding.norm x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
    have h := hV x hNpos.ne'
    simp only [hTχ, Hecke.fundamentalDyadicCone_N]
    rw [Complex.cpow_sub _ _ hN0, Complex.cpow_one, mul_div_assoc', h, Complex.ofReal_inv,
      one_div]
  have hJ : T.J s = ((∫ x in (Hecke.fundamentalDyadicCone (K := K)).piece 0,
      (mixedEmbedding.norm x)⁻¹ : ℝ) : ℂ) := by
    rw [Hecke.DyadicCone.ThetaData.J, setIntegral_congr_fun hP heq, integral_complex_ofReal]
  have hint : IntegrableOn (fun x => (mixedEmbedding.norm x)⁻¹)
      ((Hecke.fundamentalDyadicCone (K := K)).piece 0) := by
    have h := (Hecke.fundamentalDyadicCone (K := K)).integrableOn_piece_zero_norm_mul_rpow volume
      (h := fun _ => (1 : ℂ)) (integrableOn_const hfin) (-1)
    refine h.congr_fun (fun x _ => ?_) hP
    simp only [norm_one, one_mul, Real.rpow_neg_one, Hecke.fundamentalDyadicCone_N]
  have hge : ∫ x in (Hecke.fundamentalDyadicCone (K := K)).piece 0, (1 : ℝ) ≤
      ∫ x in (Hecke.fundamentalDyadicCone (K := K)).piece 0, (mixedEmbedding.norm x)⁻¹ :=
    setIntegral_mono_on (integrableOn_const hfin) hint hP fun x hx => by
      have hNpos : 0 < mixedEmbedding.norm x := (Hecke.fundamentalDyadicCone (K := K)).pos x hx.1
      have hN1 : mixedEmbedding.norm x ≤ 1 :=
        ((Hecke.fundamentalDyadicCone (K := K)).level_nonpos_iff hx.1).mp hx.2.le
      exact one_le_inv₀ hNpos |>.mpr hN1
  have hvol : 0 < ∫ x in (Hecke.fundamentalDyadicCone (K := K)).piece 0, (1 : ℝ) := by
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    exact ENNReal.toReal_pos volume_piece_zero_pos.ne' hfin
  rw [hJ]
  exact Complex.ofReal_ne_zero.mpr (hvol.trans_le hge).ne'

variable (χ : HeckeCharacter K)
    (hR : ∀ v, IsRealCharacterPresentation v.2 (χ.infiniteComponent v.1) (dR v))
    (hC : ∀ v, IsComplexCharacterPresentation v.2 (χ.infiniteComponent v.1) (dC v))

include hR hC in
/-- **Vanishing of the first-shell integral.** If `χ` is unramified and `χV t ≠ 1` for some `t`
of norm one, the first-shell integral `J(w)` of theta data with weight `χV` vanishes for every
`w`. -/
theorem J_eq_zero_of_mixedChar_ne_one
    (T : (Hecke.fundamentalDyadicCone (K := K)).ThetaData volume)
    (hTχ : T.χ = mixedChar dR dC)
    (hun : ∀ v, (topologicalData v).multiplicativeConductor (χ.finiteComponent v) = 0)
    {t : mixedSpace K} (ht : mixedEmbedding.norm t = 1) (hχt : mixedChar dR dC t ≠ 1)
    (w : ℂ) : T.J w = 0 := by
  set n := finrank ℝ (mixedSpace K) with hn
  set S0 : Set (mixedSpace K) :=
    {x | ((2 : ℝ) ^ n)⁻¹ < mixedEmbedding.norm x ∧ mixedEmbedding.norm x ≤ 1} with hS0_def
  set Φ : mixedSpace K → ℂ := fun x =>
    mixedChar dR dC x * ((mixedEmbedding.norm x : ℝ) : ℂ) ^ (w - 1) with hΦ
  have hS0 : MeasurableSet S0 :=
    (measurableSet_lt measurable_const (mixedEmbedding.continuous_norm K).measurable).inter
      (measurableSet_le (mixedEmbedding.continuous_norm K).measurable measurable_const)
  have hpiece : (Hecke.fundamentalDyadicCone (K := K)).piece 0 = fundamentalCone K ∩ S0 := by
    rw [(Hecke.fundamentalDyadicCone (K := K)).piece_zero_eq_shell]
    rfl
  have hJ : T.J w = ∫ x in fundamentalCone K, S0.indicator Φ x := by
    rw [setIntegral_indicator hS0, ← hpiece, Hecke.DyadicCone.ThetaData.J]
    simp only [hTχ, Hecke.fundamentalDyadicCone_N, Φ]
  rw [hJ]
  refine Hecke.setIntegral_fundamentalCone_eq_zero_of_comp_mul ht (h := S0.indicator Φ)
    (fun u x => ?_) ?_ (c := mixedChar dR dC t) (fun x => ?_) hχt
  · have hN : mixedEmbedding.norm (u • x) = mixedEmbedding.norm x :=
      mixedEmbedding.norm_unit_smul u x
    have hχ : mixedChar dR dC (u • x) = mixedChar dR dC x := by
      rw [unitSMul_smul, HeckeAssembly.mixedChar, Hecke.mixedCharFun_mul]
      rw [show Hecke.mixedCharFun _ _ _ _ (mixedEmbedding K (u : K)) = 1 from
        mixedChar_units χ dR hR dC hC hun u, one_mul]
    by_cases hx : x ∈ S0
    · have hux : u • x ∈ S0 := by simpa only [S0, Set.mem_ofPred_eq, hN] using hx
      rw [Set.indicator_of_mem hux, Set.indicator_of_mem hx]
      simp only [Φ, hN, hχ]
    · have hux : u • x ∉ S0 := by simpa only [S0, Set.mem_ofPred_eq, hN] using hx
      rw [Set.indicator_of_notMem hux, Set.indicator_of_notMem hx]
  · rw [integrableOn_indicator_iff hS0.nullMeasurableSet, Set.inter_comm, ← hpiece]
    have h := T.integrableOn_piece_zero w
    simp only [hTχ, Hecke.fundamentalDyadicCone_N] at h
    exact h
  · have hN : mixedEmbedding.norm (t * x) = mixedEmbedding.norm x := by
      rw [map_mul, ht, one_mul]
    have hχ : mixedChar dR dC (t * x) = mixedChar dR dC t * mixedChar dR dC x :=
      Hecke.mixedCharFun_mul _ _ _ _ t x
    by_cases hx : x ∈ S0
    · have htx : t * x ∈ S0 := by simpa only [S0, Set.mem_ofPred_eq, hN] using hx
      rw [Set.indicator_of_mem htx, Set.indicator_of_mem hx]
      simp only [Φ, hN, hχ]
      ring
    · have htx : t * x ∉ S0 := by simpa only [S0, Set.mem_ofPred_eq, hN] using hx
      rw [Set.indicator_of_notMem htx, Set.indicator_of_notMem hx, mul_zero]

end Shell

/-! ### The residue criterion -/

section Residue

variable (χ : HeckeCharacter K)
    (dR : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
    (hR : ∀ v, IsRealCharacterPresentation v.2 (χ.infiniteComponent v.1) (dR v))
    (dC : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData)
    (hC : ∀ v, IsComplexCharacterPresentation v.2 (χ.infiniteComponent v.1) (dC v))
    (aR : {v : InfinitePlace K // v.IsReal} → ℝˣ) (aC : {v : InfinitePlace K // v.IsComplex} → ℂˣ)

include hR hC

/-- If `χ ‖·‖^s` is trivial, then `e + n s = 0`: the twist can only be trivial at the unique
point `s = -e / n`. -/
theorem scalingExponent_add_eq_zero_of_trivial {s : ℂ}
    (hT : ∀ x : Ideles K, (χ.onIdeles x : ℂ) *
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ s = 1) :
    scalingExponent dR dC + finrank ℝ (mixedSpace K) * s = 0 :=
  scalingExponent_add_eq_zero dR dC (mixedChar_mul_cpow_of_trivial χ dR hR dC hC hT)

/-- **The residue criterion.** Let `T` be theta data on the fundamental cone with weight `χV`,
and let `e + n s₀ = 0`. Then the residue numerator
`(∑_C classFactor χ (classRepresentative C) s₀ · a_C(0)) · F(0) · J(s₀)` is nonzero
if and only if `χ ‖·‖^{s₀}` is trivial. -/
theorem residue_ne_zero_iff (T : (Hecke.fundamentalDyadicCone (K := K)).ThetaData volume)
    (hTχ : T.χ = mixedChar dR dC) {s₀ : ℂ}
    (he : scalingExponent dR dC + finrank ℝ (mixedSpace K) * s₀ = 0) :
    (∑ C : ClassGroup (𝓞 K), classFactor χ (classRepresentative C) s₀ *
        thetaCoeff χ (classRepresentative C) 0) * gaussF aR aC dR dC 0 * T.J s₀ ≠ 0 ↔
      ∀ x : Ideles K, (χ.onIdeles x : ℂ) *
        (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ s₀ = 1 := by
  constructor
  · intro hR0
    have hsum0 := left_ne_zero_of_mul (left_ne_zero_of_mul hR0)
    have hJ0 := right_ne_zero_of_mul hR0
    have hun : ∀ v, (topologicalData v).multiplicativeConductor (χ.finiteComponent v) = 0 := by
      intro v
      by_contra hv
      apply hsum0
      refine Finset.sum_eq_zero fun C _ => ?_
      rw [thetaCoeff_zero_of_ramified χ _ hv, mul_zero]
    have hV1 : ∀ t : mixedSpace K, mixedEmbedding.norm t = 1 → mixedChar dR dC t = 1 := by
      intro t ht
      by_contra hχt
      exact hJ0 (J_eq_zero_of_mixedChar_ne_one dR dC χ hR hC T hTχ hun ht hχt s₀)
    have hV := mixedChar_mul_cpow_eq_one dR dC hV1 he
    have hsum : ∑ C : ClassGroup (𝓞 K), classFactor χ (classRepresentative C) s₀ ≠ 0 := by
      simpa only [thetaCoeff_zero_of_unramified χ _ hun, mul_one] using hsum0
    exact (trivial_iff χ dR hR dC hC s₀).mpr
      ⟨hun, hV, classFactor_eq_one_of_sum_ne_zero χ dR hR dC hC hun hV hsum⟩
  · intro hT
    have hun := conductor_eq_zero_of_trivial χ hT
    have hV := mixedChar_mul_cpow_of_trivial χ dR hR dC hC hT
    have hsum : ∑ C : ClassGroup (𝓞 K), classFactor χ (classRepresentative C) s₀ *
        thetaCoeff χ (classRepresentative C) 0 = Fintype.card (ClassGroup (𝓞 K)) := by
      simp only [classFactor_eq_one_of_trivial χ hT, thetaCoeff_zero_of_unramified χ _ hun,
        mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum, gaussF_zero_eq_one dR dC aR aC hV, mul_one]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (J_ne_zero dR dC T hTχ hV)

end Residue

end Langlands.Global.HeckePoles

end
