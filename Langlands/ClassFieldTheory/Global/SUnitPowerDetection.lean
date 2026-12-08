/-
The proof of `exists_pow_eq_of_mem_localPowers` in this file is adapted from the proof of
`GlobalClassFieldTheory.GlobalClassFields.principalIdelePowerLocalUnitSubgroup_eq_sUnitNthPowers_on_kummerNormSupport`
in `Nyll/ClassFieldTheory/GlobalClassFieldTheory/GlobalClassFields/SUnitKummerNormCore.lean` of
NYLL (https://github.com/n-yamaguchi-0729/NYLL), commit
fe40c03df1b2b195053fdd63305571d97c73ce48: the normality of the principal relative idele
subgroup, the passage from local norms to a global idele-class norm, the comparison of the norm
ranges, and the descent of the chosen root once the Kummer extension has degree one. The source
file carries the following notice.

  Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Naganori Yamaguchi (assisted by OpenAI Codex)

NYLL's license, the Apache License, Version 2.0, and its notices are retained at
`licenses/NYLL/LICENSE` and `licenses/NYLL/NOTICE`.
Modified in Langlands-lib, 8 December 2026: the set of places, which there is enlarged to NYLL's
`sUnitKummerNormSupport`, is here the given set `S`. The principality of the ring of `S`-integers
(through `supportedAt_sup_principalSubgroup_eq_top`) and the hypothesis that `n` has valuation
one at every finite place outside `S` replace that enlargement. The result is stated for a single
`S`-unit of Mathlib (`Set.unit`) with local `n`-th roots in Mathlib's completions, instead of as
an equality of NYLL's subgroups.
-/
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.SUnitKummerNormCore
import Langlands.Global.Arithmetic.SIntegerUniformizers

/-!
# Global `n`-th roots of `S`-units from local `n`-th roots

This file belongs to the Library. It proves, with the global class field theory of the NYLL
library (the copy under `Nyll/`), a Hasse principle for `n`-th powers of `S`-units, stated in
Mathlib's vocabulary.

Let `K` be a number field containing a primitive `n`-th root of unity, and `S` a finite set of
finite places such that the ring of `S`-integers is principal and `n` is a unit at every finite
place outside `S`. An `S`-unit `b` that is an `n`-th power in every archimedean completion and
in the completion at every place of `S` is an `n`-th power in `K`.

The proof is that of NYLL's
`GlobalClassFieldTheory.GlobalClassFields.principalIdelePowerLocalUnitSubgroup_eq_sUnitNthPowers_on_kummerNormSupport`,
which proves the same conclusion for a set of places enlarged by NYLL's
`sufficientlyLargeFiniteSet`; here the enlargement is replaced by the principality of the ring
of `S`-integers. Let `M = K(ⁿ√b)` be NYLL's chosen simple Kummer extension, finite abelian
because `K` contains the `n`-th roots of unity. It splits completely at the places of `S` and
the local norms at the archimedean places are surjective, because `b` is an `n`-th power there;
it is unramified at the finite places outside `S`, because `b` and `n` are units there. Every
idele is the product of a principal idele and an idele that is a unit outside `S`
(`supportedAt_sup_principalSubgroup_eq_top`, from the principality of the `S`-integers), and
the latter is a norm from `M` place by place, hence a global norm. So the idele-class norm from
`M` is surjective, and since its index is `[M : K]` (NYLL's
`GlobalClassFieldTheory.Reciprocity.ideleClassNorm_index_eq_finrank_abelian`), `M = K`, and the
chosen root of `b` lies in `K`.

## Main declarations

* `supportedAt_sup_principalSubgroup_eq_top`: if the ring of `S`-integers is principal, every
  NYLL idele is the product of an idele that is a unit at every finite place outside `S` and a
  principal idele.
* `exists_pow_eq_of_mem_localPowers`: the Hasse principle for `n`-th powers of `S`-units above.
-/

namespace Langlands.ClassFieldTheory.Global.SUnitPowerDetection

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero
open GlobalClassFieldTheory.ClassFieldAxiom KummerTheory
open scoped NumberField

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- If the ring of `S`-integers is principal, every idele of NYLL's idele group
`_root_.IdeleGroup K` is the product of an idele that is a unit at every finite place outside `S`
and a principal idele. -/
theorem supportedAt_sup_principalSubgroup_eq_top (S : Set (HeightOneSpectrum (𝓞 K)))
    (hS : IsPrincipalIdealRing (S.integer K)) :
    _root_.IdeleGroup.supportedAt (K := K) S ⊔ _root_.IdeleGroup.principalSubgroup K = ⊤ := by
  classical
  apply top_unique
  intro a _
  obtain ⟨T, hT⟩ := _root_.IdeleGroup.exists_finset_supportedAt a
  let d : HeightOneSpectrum (𝓞 K) →₀ ℤ :=
    Finsupp.onFinset T
      (fun v => if v ∈ T then log (Valued.v ((a.2 v : (v.adicCompletion K)ˣ) :
        v.adicCompletion K)) else 0)
      (by
        intro v hv
        by_contra h
        simp [h] at hv)
  obtain ⟨x, hx⟩ :=
    Langlands.Global.Arithmetic.SIntegerUniformizers.exists_valuation_eq_exp (K := K) hS d
  have hmem : a * _root_.IdeleGroup.principalIdele K x⁻¹ ∈
      _root_.IdeleGroup.supportedAt (K := K) S := by
    rw [_root_.IdeleGroup.mem_supportedAt_iff]
    intro v hv
    rw [adicCompletionIntegers.mem_units_iff_valued_eq_one]
    change Valued.v ((a.2 v : v.adicCompletion K) *
      (((x⁻¹ : Kˣ) : K) : v.adicCompletion K)) = 1
    rw [map_mul, valuedAdicCompletion_eq_valuation', Units.val_inv_eq_inv_val, map_inv₀,
      hx v hv]
    have hd : d v = if v ∈ T then log (Valued.v ((a.2 v : (v.adicCompletion K)ˣ) :
        v.adicCompletion K)) else 0 := rfl
    by_cases hvT : v ∈ T
    · rw [hd]
      simp only [hvT, ite_true]
      have hne : Valued.v ((a.2 v : (v.adicCompletion K)ˣ) : v.adicCompletion K) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr (a.2 v).ne_zero
      rw [exp_log hne, mul_inv_cancel₀ hne]
    · have hunit := hT v hvT
      rw [adicCompletionIntegers.mem_units_iff_valued_eq_one] at hunit
      rw [hd]
      simp only [hvT, ite_false, exp_zero, inv_one, mul_one]
      exact hunit
  have ha : a = (a * _root_.IdeleGroup.principalIdele K x⁻¹) *
      _root_.IdeleGroup.principalIdele K x := by
    rw [map_inv, inv_mul_cancel_right]
  rw [ha]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hmem) (Subgroup.mem_sup_right ⟨x, rfl⟩)

/-- **Hasse principle for `n`-th powers of `S`-units.** Let `K` contain a primitive `n`-th root
of unity and let `S` be a finite set of finite places such that the ring of `S`-integers is
principal and `n` has valuation one at every finite place outside `S`. An `S`-unit `b` that is
an `n`-th power in the completion at every archimedean place and at every place of `S` is the
`n`-th power of an element of `Kˣ`. -/
theorem exists_pow_eq_of_mem_localPowers (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : IsPrincipalIdealRing ((S : Set (HeightOneSpectrum (𝓞 K))).integer K))
    (hn : ∀ v ∉ S, v.valuation K (n : K) = 1)
    (b : Kˣ) (hb : b ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K)
    (hinf : ∀ w : NumberField.InfinitePlace K,
      Units.map (algebraMap K w.Completion).toMonoidHom b ∈
        (powMonoidHom n : w.Completionˣ →* w.Completionˣ).range)
    (hfin : ∀ v ∈ S,
      Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom b ∈
        (powMonoidHom n : (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range) :
    ∃ c : Kˣ, c ^ n = b := by
  classical
  let N : ℕ+ := ⟨n, NeZero.pos n⟩
  have hnK : ((N : ℕ) : K) ≠ 0 := by
    change (n : K) ≠ 0
    exact_mod_cast NeZero.ne n
  have hmu : (primitiveRoots (N : ℕ) K).Nonempty := hζ
  have hLarge :
      _root_.IdeleGroup.supportedAt (K := K) (S : Set (HeightOneSpectrum (𝓞 K))) ⊔
        _root_.IdeleGroup.principalSubgroup K = ⊤ :=
    supportedAt_sup_principalSubgroup_eq_top _ hS
  let M := KummerTheory.chosenSimpleKummerExtension K N hnK b
  let : FiniteDimensional K M :=
    KummerTheory.chosenSimpleKummerExtension_finiteDimensional K N hnK b
  let : IsAbelianGalois K M :=
    KummerTheory.chosenSimpleKummerExtension_isAbelianGalois K N hnK hmu b
  let : NumberField M := NumberField.of_module_finite K M
  let : (RelativeIdeleGroup.principalSubgroup K M).Normal :=
    ⟨fun x hx g => by
      have hconj : g * x * g⁻¹ = x := by
        rw [mul_comm g x, mul_assoc, mul_inv_cancel, mul_one]
      rwa [hconj]⟩
  have hSplitS : ∀ w : HeightOneSpectrum (𝓞 K), w ∈ S →
      _root_.FinitePlaceSplitsCompletely (K := K) (L := M) w := by
    intro w hw
    simpa only [M] using
      KummerTheory.chosenSimpleKummerExtension_finitePlaceSplitsCompletely_of_mem_nthPowerSubgroup
        (K := K) N hnK hmu b w (hfin w hw)
  have hInfiniteTop : ∀ w : NumberField.InfinitePlace K,
      _root_.infiniteTensorNormSubgroup (K := K) (L := M) w = ⊤ := by
    intro w
    simpa only [M] using
      chosenSimpleKummerExtension_infiniteTensorNormSubgroup_eq_top_of_mem_nthPowerSubgroup
        (K := K) N hnK hmu b w (hinf w)
  have hAway : ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S →
      _root_.ChosenFinitePlaceIsUnramified (K := K) (L := M) w := by
    intro w hw
    have hbVal : w.valuation K (b : K) = 1 :=
      Set.unit_valuation_eq_one (S : Set (HeightOneSpectrum (𝓞 K))) K ⟨b, hb⟩
        (by simpa using hw)
    have hnVal : w.valuation K ((N : ℕ) : K) = 1 := hn w hw
    simpa only [M] using
      KummerTheory.chosenSimpleKummerExtension_chosenFinitePlaceIsUnramified_of_valuation_eq_one
        (K := K) N hnK hmu b w hbVal hnVal
  have hNormTop : (RelativeIdeleGroup.Cohomology.ideleClassNorm K M).range = ⊤ := by
    apply top_unique
    intro c _
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (_root_.IdeleGroup.principalSubgroup K) c
    have ha : a ∈ _root_.IdeleGroup.supportedAt (K := K) (S : Set (HeightOneSpectrum (𝓞 K))) ⊔
        _root_.IdeleGroup.principalSubgroup K := by
      rw [hLarge]
      exact Subgroup.mem_top a
    rcases Subgroup.mem_sup.mp ha with ⟨u, hu, q, hq, huq⟩
    have hInfinite : ∀ w : NumberField.InfinitePlace K,
        _root_.IdeleGroup.infiniteComponent w u ∈
          _root_.infiniteTensorNormSubgroup (K := K) (L := M) w := by
      intro w
      rw [hInfiniteTop w]
      exact Subgroup.mem_top _
    have hFinite : ∀ w : HeightOneSpectrum (𝓞 K),
        _root_.IdeleGroup.finiteComponent w u ∈ (localTensorNorm (K := K) (L := M) w).range := by
      intro w
      rw [_root_.finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup (K := K) (L := M) w]
      by_cases hwS : w ∈ S
      · rw [_root_.chosenFinitePlaceLocalNormSubgroup_eq_top_of_splitsCompletely
          (K := K) (L := M) w (hSplitS w hwS)]
        exact Subgroup.mem_top _
      · apply _root_.adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup
          (K := K) (L := M) w (hAway w hwS)
        exact (_root_.IdeleGroup.mem_supportedAt_iff (K := K)
          (S : Set (HeightOneSpectrum (𝓞 K))) u).mp hu w (by simpa using hwS)
    have huNorm : u ∈ (RelativeIdeleGroup.norm K M).range :=
      (_root_.mem_relativeIdeleNorm_range_iff_localTensorNorms (K := K) (L := M) u).2
        ⟨hInfinite, hFinite⟩
    obtain ⟨z, hz⟩ := huNorm
    refine ⟨QuotientGroup.mk' (RelativeIdeleGroup.principalSubgroup K M) z, ?_⟩
    rw [RelativeIdeleGroup.Cohomology.ideleClassNorm_mk, hz]
    change QuotientGroup.mk' (_root_.IdeleGroup.principalSubgroup K) u =
      QuotientGroup.mk' (_root_.IdeleGroup.principalSubgroup K) a
    have hqOne : QuotientGroup.mk' (_root_.IdeleGroup.principalSubgroup K) q = 1 :=
      (QuotientGroup.eq_one_iff q).mpr hq
    rw [← huq, map_mul, hqOne]
    exact (mul_one (QuotientGroup.mk' (_root_.IdeleGroup.principalSubgroup K) u :
      _root_.IdeleClassGroup K)).symm
  have hLower : Module.finrank K M ≤
      (RelativeIdeleGroup.Cohomology.ideleClassNorm K M).range.index :=
    le_of_eq (by
      have hrange : (_root_.ideleClassNorm K M).range =
          (RelativeIdeleGroup.Cohomology.ideleClassNorm K M).range :=
        ordinaryIdeleClassNorm_range_eq_relative
      rw [← hrange]
      exact (GlobalClassFieldTheory.Reciprocity.ideleClassNorm_index_eq_finrank_abelian K M).symm)
  have hDegreeLe : Module.finrank K M ≤ 1 := by
    simpa only [hNormTop, Subgroup.index_top] using hLower
  have hDegree : Module.finrank K M = 1 := le_antisymm hDegreeLe Module.finrank_pos
  have hAlgMap : Function.Bijective (algebraMap K M) :=
    (Algebra.finrank_eq_one_iff_bijective_algebraMap).mp hDegree
  let beta : Mˣ := KummerTheory.chosenSimpleKummerRootUnit K N hnK b
  have hbeta : beta ^ (N : ℕ) = Units.map (algebraMap K M).toMonoidHom b := by
    simpa only [M, beta] using KummerTheory.chosenSimpleKummerRootUnit_pow K N hnK b
  obtain ⟨x, hx⟩ := hAlgMap.2 (beta : M)
  have hx_ne : x ≠ 0 := by
    intro hx_zero
    apply beta.ne_zero
    calc (beta : M) = algebraMap K M x := hx.symm
      _ = 0 := by rw [hx_zero, map_zero]
  refine ⟨Units.mk0 x hx_ne, ?_⟩
  apply Units.ext
  apply (algebraMap K M).injective
  change algebraMap K M (x ^ n) = algebraMap K M (b : K)
  calc algebraMap K M (x ^ n) = (beta : M) ^ (N : ℕ) := by rw [map_pow, hx]; rfl
    _ = algebraMap K M (b : K) := by simpa using congrArg Units.val hbeta

end Langlands.ClassFieldTheory.Global.SUnitPowerDetection
