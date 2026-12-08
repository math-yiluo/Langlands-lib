import Langlands.Global.Hecke.HeckeClassMellin
import Langlands.Global.Factors.HeckeFiniteEpsilon
import Langlands.Global.Factors.HeckeEulerProduct

/-!
# When is a twist `χ‖·‖^s` of a Hecke character trivial?

Let `χ` be a Hecke character of a number field `K`, with archimedean presentations `dR`, `dC`
and mixed-space character `χV` (`Hecke.mixedCharFun` of the parities, exponents and weights),
and let `s : ℂ`. This module expresses the triviality of the idele character
`x ↦ χ(x) ‖x‖^s` through three conditions on the data entering the theta series of `χ`:

* every finite component of `χ` has conductor zero;
* `χV y · N(y)^s = 1` for every `y` of nonzero norm in the mixed space;
* the class factor `classFactor χ d s` is `1` for every finite divisor `d`.

The main formula (`onIdeles_mul_cpow_eq`) says that for `χ` unramified at every finite place,
`χ(x) ‖x‖^s = χV(x_∞) N(x_∞)^s · classFactor χ (div x) s` for every idele `x`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Topology NumberField NumberField.InfinitePlace
open scoped NumberField NNReal

namespace Langlands.Global.HeckePoles

open Langlands.LocalFactor.PadicAbelian Langlands.Global.CompletionPadic
open Langlands.ClassFieldTheory.Global Langlands.Global.HeckeDivisor
open Langlands.Global.HeckeTheta Langlands.LocalFactor.Archimedean
open Langlands.Global.HeckeFunctionalEquation
open Langlands.Global.HeckeAssembly (mixedChar)
open IsDedekindDomain

universe u

variable {K : Type u} [Field K] [NumberField K]

local instance : DecidableEq (FinitePlace K) := Classical.decEq _

/-- At a place of conductor zero, a finite component is determined by its value at the
uniformizer: `χ_v(y) = χ_v(π_v) ^ ord(y)`. -/
theorem finiteComponent_eq_zpow (χ : HeckeCharacter K) (v : FinitePlace K)
    (hv : (topologicalData v).multiplicativeConductor (χ.finiteComponent v) = 0)
    (y : (FiniteCompletion K v)ˣ) :
    (χ.finiteComponent v y : ℂ) =
      (χ.finiteComponent v (uniformizerUnit (topologicalData v)) : ℂ) ^
        (topologicalData v).ord (y : FiniteCompletion K v) := by
  have h1 := character_eq_one_of_conductor_eq_zero (topologicalData v)
    (χ.finiteComponent v) hv _ (ord_uniformizerUnit_zpow_inv_mul (topologicalData v) y)
  have hy := (mul_inv_cancel_left
    (uniformizerUnit (topologicalData v) ^ (topologicalData v).ord (y : FiniteCompletion K v))
    y).symm
  conv_lhs => rw [hy]
  rw [map_mul, h1, mul_one, map_zpow, Units.val_zpow_eq_zpow_val]

/-- The complex power `Nm(d)^(-s)` of the norm of a finite divisor is the product of the local
spectral variables. -/
theorem norm_cpow_neg_eq_prod (d : FinitePlaceDivisor K) (s : ℂ) (S : Finset (FinitePlace K))
    (hS : d.support ⊆ S) :
    ((HeckeDivisor.norm d : ℝ) : ℂ) ^ (-s) =
      ∏ v ∈ S, spectralVariable (topologicalData v) s ^ d v := by
  have hN : HeckeDivisor.norm d = ∏ v ∈ d.support, (Ideal.absNorm v.asIdeal : ℝ) ^ d v := rfl
  have hpos : ∀ v ∈ d.support, (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) ^ d v := fun v _ =>
    zpow_pos (lt_trans zero_lt_one (by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)) _
  have hprod := Finset.prod_pos hpos
  rw [← Finset.prod_subset hS (fun v _ hv => by
      rw [Finsupp.notMem_support_iff.mp hv, zpow_zero]),
    hN, Complex.cpow_def_of_ne_zero (by exact_mod_cast hprod.ne'),
    ← Complex.ofReal_log hprod.le, Real.log_prod (fun v hv => (hpos v hv).ne'),
    Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro v _
  rw [spectralVariable_zpow, HeckeEulerProduct.residueCardinality_eq, Real.log_zpow]
  push_cast
  congr 1
  ring

/-- Outside `nonunitPlaces x`, the divisor of the idele `x` vanishes. -/
theorem ideleDivisor_eq_zero_of_notMem (x : Ideles K) {v : FinitePlace K}
    (hv : v ∉ nonunitPlaces x) : ideleDivisor x v = 0 := by
  rw [ideleDivisor_apply, ideleOrder_eq_zero_iff]
  exact (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one
    (K := K) (v := v) (a := ideleCoordinate v x)).mp
    ⟨integral_of_not_mem_nonintegralPlaces x.val.2 v (fun h => hv (by
        unfold nonunitPlaces; exact Finset.mem_union_left _ h)),
      integral_of_not_mem_nonintegralPlaces x.inv.2 v (fun h => hv (by
        unfold nonunitPlaces; exact Finset.mem_union_right _ h))⟩

theorem support_ideleDivisor_subset (x : Ideles K) :
    (ideleDivisor x).support ⊆ nonunitPlaces x := fun v hv => by
  by_contra h
  exact (Finsupp.mem_support_iff.mp hv) (ideleDivisor_eq_zero_of_notMem x h)

section Mixed

variable (χ : HeckeCharacter K)
    (dR : {v : InfinitePlace K // v.IsReal} → RealCharacterData)
    (hR : ∀ v, IsRealCharacterPresentation v.2 (χ.infiniteComponent v.1) (dR v))
    (dC : {v : InfinitePlace K // v.IsComplex} → ComplexCharacterData)
    (hC : ∀ v, IsComplexCharacterPresentation v.2 (χ.infiniteComponent v.1) (dC v))

include hR hC

/-- **The twisted character in coordinates.** If every finite component of `χ` has conductor
zero, then for every idele `x`,
`χ(x) ‖x‖^s = χV(x_∞) N(x_∞)^s · classFactor χ (div x) s`. -/
theorem onIdeles_mul_cpow_eq
    (hun : ∀ v, (topologicalData v).multiplicativeConductor (χ.finiteComponent v) = 0)
    (s : ℂ) (x : Ideles K) :
    (χ.onIdeles x : ℂ) * (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ s =
      (mixedChar dR dC (mixedInfiniteUnit x : mixedEmbedding.mixedSpace K) *
        ((mixedEmbedding.norm (mixedInfiniteUnit x : mixedEmbedding.mixedSpace K) : ℝ) : ℂ) ^ s) *
        classFactor χ (ideleDivisor x) s := by
  classical
  set S := multiplicativeIntegralControl χ ∪ nonunitPlaces x with hS_def
  have hχ := character_eq_mixed_mul_finite χ dR hR dC hC x S Finset.subset_union_left
    Finset.subset_union_right
  have hdS : (ideleDivisor x).support ⊆ S :=
    (support_ideleDivisor_subset x).trans Finset.subset_union_right
  have hNpos := norm_mixedInfiniteUnit_pos x
  rw [hχ, full_eq_mixed_mul_divisor_norm_inv, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hNpos.le (inv_nonneg.mpr (norm_pos _).le),
    Hecke.ofReal_inv_cpow_of_nonneg (norm_pos _).le, norm_cpow_neg_eq_prod _ s S hdS]
  have hloc : ∀ v, (χ.finiteComponent v (finiteIdeleProjection K v x) : ℂ) =
      (χ.finiteComponent v (uniformizerUnit (topologicalData v)) : ℂ) ^ ideleDivisor x v := by
    intro v
    rw [finiteComponent_eq_zpow χ v (hun v), ideleDivisor_apply_eq_ord]
    rfl
  have hcf : classFactor χ (ideleDivisor x) s = ∏ v ∈ S,
      ((χ.finiteComponent v (uniformizerUnit (topologicalData v)) : ℂ) *
        spectralVariable (topologicalData v) s) ^ ideleDivisor x v := by
    rw [classFactor]
    exact Finset.prod_subset hdS (fun v _ hv => by
      rw [Finsupp.notMem_support_iff.mp hv, zpow_zero])
  have hfin : ∏ v ∈ S, (χ.finiteComponent v (finiteIdeleProjection K v x) : ℂ) =
      ∏ v ∈ S, (χ.finiteComponent v (uniformizerUnit (topologicalData v)) : ℂ) ^
        ideleDivisor x v :=
    Finset.prod_congr rfl fun v _ => hloc v
  rw [hcf, hfin]
  simp_rw [mul_zpow]
  rw [Finset.prod_mul_distrib]
  ring

omit hR hC in
/-- If `χ‖·‖^s` is trivial, every finite component of `χ` has conductor zero. -/
theorem conductor_eq_zero_of_trivial {s : ℂ}
    (hT : ∀ x : Ideles K, (χ.onIdeles x : ℂ) *
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ s = 1) (v : FinitePlace K) :
    (topologicalData v).multiplicativeConductor (χ.finiteComponent v) = 0 := by
  apply multiplicativeConductor_eq_zero_of_isUnramifiedAt
  intro a ha
  have hval : Valued.v (a : FiniteCompletion K v) = 1 :=
    (HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one
      (K := K) (v := v) (a := a)).mp ha
  have hnorm : ‖(a : FiniteCompletion K v)‖ = 1 :=
    (Valued.toNormedField.norm_eq_one_iff (x := (a : FiniteCompletion K v))).mpr hval
  have h := hT (finiteIdeleInclusion K v a)
  rw [IdeleAbsoluteValue.coe_full_finiteIdeleInclusion, hnorm, Complex.ofReal_one,
    Complex.one_cpow, mul_one] at h
  exact Units.ext h

omit hR hC in
/-- If `χ‖·‖^s` is trivial, every class factor `classFactor χ d s` is `1`. -/
theorem classFactor_eq_one_of_trivial {s : ℂ}
    (hT : ∀ x : Ideles K, (χ.onIdeles x : ℂ) *
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ s = 1) (d : FinitePlaceDivisor K) :
    classFactor χ d s = 1 := by
  rw [classFactor]
  refine Finset.prod_eq_one fun v _ => ?_
  have h := hT (finiteIdeleInclusion K v (uniformizerUnit (topologicalData v)))
  rw [IdeleAbsoluteValue.coe_full_finiteIdeleInclusion, HeckeEulerProduct.norm_uniformizerUnit,
    Hecke.ofReal_inv_cpow_of_nonneg (Nat.cast_nonneg _)] at h
  have hsv : spectralVariable (topologicalData v) s =
      ((Ideal.absNorm v.asIdeal : ℝ) : ℂ) ^ (-s) := by
    have hq : (0 : ℝ) < Ideal.absNorm v.asIdeal := lt_trans zero_lt_one (by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)
    rw [spectralVariable, HeckeEulerProduct.residueCardinality_eq,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hq.ne'), ← Complex.ofReal_log hq.le]
    congr 1
    push_cast
    ring
  rw [hsv]
  have h' : (χ.finiteComponent v (uniformizerUnit (topologicalData v)) : ℂ) *
      ((Ideal.absNorm v.asIdeal : ℝ) : ℂ) ^ (-s) = 1 := h
  rw [h', one_zpow]

omit hR hC in
/-- An idele with prescribed archimedean component `y` and finite part `1`. -/
def infiniteIdeleOf (y : (mixedEmbedding.mixedSpace K)ˣ) : Ideles K :=
  infiniteIdelesInclusion K
    (Units.map (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm.toMonoidHom y)

omit hR hC in
theorem mixedInfiniteUnit_infiniteIdeleOf (y : (mixedEmbedding.mixedSpace K)ˣ) :
    mixedInfiniteUnit (infiniteIdeleOf y) = y := by
  apply Units.ext
  rw [mixedInfiniteUnit_val]
  exact (InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply _

omit hR hC in
theorem ideleDivisor_infiniteIdeleOf (y : (mixedEmbedding.mixedSpace K)ˣ) :
    ideleDivisor (infiniteIdeleOf y) = 0 := by
  rw [ideleDivisor_eq_zero_iff]
  intro w
  change Valued.v (1 : w.adicCompletion K) = 1
  exact map_one _

/-- If `χ‖·‖^s` is trivial, then `χV y · N(y)^s = 1` for every `y` of nonzero norm. -/
theorem mixedChar_mul_cpow_of_trivial {s : ℂ}
    (hT : ∀ x : Ideles K, (χ.onIdeles x : ℂ) *
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ s = 1)
    (y : mixedEmbedding.mixedSpace K) (hy : mixedEmbedding.norm y ≠ 0) :
    mixedChar dR dC y * ((mixedEmbedding.norm y : ℝ) : ℂ) ^ s = 1 := by
  set yu : (mixedEmbedding.mixedSpace K)ˣ :=
    ⟨y, y⁻¹, Hecke.mul_inv_cancel_of_norm_ne_zero hy,
      by rw [mul_comm]; exact Hecke.mul_inv_cancel_of_norm_ne_zero hy⟩ with hyu
  have h := hT (infiniteIdeleOf yu)
  rw [onIdeles_mul_cpow_eq χ dR hR dC hC (conductor_eq_zero_of_trivial χ hT) s,
    ideleDivisor_infiniteIdeleOf, mixedInfiniteUnit_infiniteIdeleOf] at h
  have h0 : classFactor χ 0 s = 1 := by simp [classFactor]
  rw [h0, mul_one] at h
  exact h

/-- **Triviality criterion.** `χ‖·‖^s` is trivial if and only if every finite component of
`χ` has conductor zero, `χV y · N(y)^s = 1` for every `y` of nonzero norm, and every class
factor `classFactor χ d s` is `1`. -/
theorem trivial_iff (s : ℂ) :
    (∀ x : Ideles K, (χ.onIdeles x : ℂ) *
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ s = 1) ↔
    (∀ v, (topologicalData v).multiplicativeConductor (χ.finiteComponent v) = 0) ∧
    (∀ y : mixedEmbedding.mixedSpace K, mixedEmbedding.norm y ≠ 0 →
      mixedChar dR dC y * ((mixedEmbedding.norm y : ℝ) : ℂ) ^ s = 1) ∧
    (∀ d : FinitePlaceDivisor K, classFactor χ d s = 1) := by
  constructor
  · intro hT
    exact ⟨conductor_eq_zero_of_trivial χ hT, mixedChar_mul_cpow_of_trivial χ dR hR dC hC hT,
      classFactor_eq_one_of_trivial χ hT⟩
  · rintro ⟨hun, hV, hd⟩ x
    rw [onIdeles_mul_cpow_eq χ dR hR dC hC hun s x, hd, mul_one]
    exact hV _ (norm_mixedInfiniteUnit_pos x).ne'

end Mixed

end Langlands.Global.HeckePoles

end
