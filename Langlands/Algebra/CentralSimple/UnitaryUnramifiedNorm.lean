import Langlands.Algebra.CentralSimple.UnitaryNonsplitPlace
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm

/-! # Norms in a quadratic field at an unramified finite place -/

noncomputable section

open NumberField IsDedekindDomain Module Filter
open Langlands.Global.AdelicFunctoriality Langlands.GroupScheme.SU3Root
open scoped WithZero Valued Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.CentralSimple.UnitaryNonsplitPlace

universe u

variable {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    (w : Langlands.Global.FinitePlace F)
    (h : ¬ IsSquare (algebraMap F (w.adicCompletion F) (UnitaryLocalQuadratic.skewSq F E)))
    (q : FinitePlacesAbove E w)

local notation "K" => w.adicCompletion F
local notation "L" => HeightOneSpectrum.adicCompletion E (Subtype.val q)
local notation "c" => completedConj w h q
local notation "s" => completedConjEquiv w h q

/-- Conjugation preserves the normalized valuation of the completed center. -/
theorem valuation_completedConj (x : L) : (Valued.v (c x) : ℤᵐ⁰) = Valued.v x := by
  let v : Valuation L ℤᵐ⁰ := Valued.v
  let σ := s
  have hv : Function.Surjective v := q.1.valuedAdicCompletion_surjective E
  have hs : Continuous σ := σ.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have hlt (z : L) : v z < 1 ↔ Tendsto (fun n : ℕ => z ^ n) atTop (nhds 0) :=
    Valued.toNormedField.norm_lt_one_iff.symm.trans
      tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.symm
  have hconj (z : L) (hz : v z < 1) : v (c z) < 1 := by
    apply (hlt _).2
    change Tendsto (fun n : ℕ => σ z ^ n) atTop (nhds 0)
    have hlim : Tendsto (fun n : ℕ => σ (z ^ n)) atTop (nhds (σ 0)) :=
      (hs.continuousAt (x := 0)).tendsto.comp ((hlt z).1 hz)
    simpa only [map_pow, map_zero] using hlim
  have heq : (v.comap σ.toRingHom).IsEquiv v := by
    apply Valuation.isEquiv_iff_val_lt_one.mpr
    intro z
    change v (c z) < 1 ↔ v z < 1
    constructor
    · intro hz
      simpa only [Langlands.Shimura.AlgebraInvolution.apply_apply] using hconj (c z) hz
    · exact hconj z
  exact DFunLike.congr_fun
    (valuation_eq_of_isEquiv_of_surjective heq (hv.comp σ.surjective) hv) x

/-- A nonzero fixed element whose value is an even power is a conjugation norm
when the quadratic extension is unramified. -/
theorem exists_conj_mul_eq_of_valuation_pow
    (he : q.1.asIdeal.ramificationIdx (𝓞 F) = 1) {d : ℕ} (hd : Even d)
    (z a : L) (ha : a ≠ 0) (hz : c z = z)
    (hval : (Valued.v z : ℤᵐ⁰) = Valued.v a ^ d) :
    ∃ b : L, c b * b = z := by
  classical
  have : Algebra.IsQuadraticExtension K L := ⟨finrank_completion_eq_two w h q⟩
  have : CharZero K :=
    charZero_of_injective_algebraMap (algebraMap F K).injective
  have : CharZero L :=
    charZero_of_injective_algebraMap (algebraMap K L).injective
  have : Algebra.IsSeparable K L := inferInstance
  have hs : s = conjugation K L := conjugation_unique K L s (completedConjEquiv_ne_one w h q)
  let x : K := Algebra.trace K L z / 2
  have hx : algebraMap K L x = z := by
    rw [show x = Algebra.trace K L z / 2 from rfl, map_div₀, map_ofNat, algebraMap_trace,
      ← hs, completedConjEquiv_apply, hz, ← two_mul, mul_comm, mul_div_cancel_right₀ _ two_ne_zero]
  have hvaluation (y : K) : (Valued.v (algebraMap K L y) : ℤᵐ⁰) = Valued.v y := by
    change Valued.v (FiniteExtension.completionMap w q.1 y) = _
    rw [FiniteExtension.valuation_completionMap, he, pow_one]
  obtain ⟨t, ht⟩ := w.valuedAdicCompletion_surjective F (Valued.v a)
  have hvt : (Valued.v t : ℤᵐ⁰) ≠ 0 := by
    rw [ht]
    exact fun ha' => ha ((Valuation.zero_iff Valued.v).1 ha')
  have ht0 : t ≠ 0 := fun ht0 => hvt (by rw [ht0, map_zero])
  let y : K := x / t ^ d
  have hxy : y * t ^ d = x := div_mul_cancel₀ _ (pow_ne_zero _ ht0)
  have hyv : (Valued.v y : ℤᵐ⁰) = 1 := by
    have hvx : (Valued.v x : ℤᵐ⁰) = Valued.v t ^ d := by
      rw [← hvaluation x, hx, hval, ht]
    change Valued.v (x / t ^ d) = 1
    rw [map_div₀, map_pow, hvx, div_self (pow_ne_zero _ hvt)]
  have hy0 : y ≠ 0 := fun hy0 => one_ne_zero (hyv.symm.trans (by rw [hy0, map_zero]))
  obtain ⟨b, _, hb⟩ := FiniteExtension.exists_localNorm_eq_of_ramificationIdx_eq_one w q.1 he
    (Units.mk0 y hy0) hyv
  have hnorm : c (b : L) * (b : L) = algebraMap K L y := by
    have h := Algebra.norm_eq_prod_automorphisms K (b : L)
    rw [quadratic_aut_univ K L, Finset.prod_insert, Finset.prod_singleton] at h
    · simpa only [AlgEquiv.one_apply, one_mul, ← hs, completedConjEquiv_apply, mul_comm,
        show Algebra.norm K (b : L) = y from hb] using h.symm
    · exact fun hmem => conjugation_ne_one K L ((Finset.mem_singleton.mp hmem).symm)
  refine ⟨(b : L) * (algebraMap K L t) ^ (d / 2), ?_⟩
  calc
    c ((b : L) * (algebraMap K L t) ^ (d / 2)) *
        ((b : L) * (algebraMap K L t) ^ (d / 2)) =
        (c (b : L) * (b : L)) * ((algebraMap K L t) ^ (d / 2) *
          (algebraMap K L t) ^ (d / 2)) := by
      change s _ * _ = _
      rw [map_mul, map_pow, AlgEquiv.commutes, completedConjEquiv_apply]
      ac_rfl
    _ = z := by
      have hdd : d / 2 + d / 2 = d := by obtain ⟨k, hk⟩ := hd; omega
      rw [hnorm, ← pow_add, hdd, ← map_pow, ← map_mul, hxy, hx]

end Langlands.CentralSimple.UnitaryNonsplitPlace
