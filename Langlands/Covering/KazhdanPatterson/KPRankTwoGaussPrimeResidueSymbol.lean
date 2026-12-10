import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussPrimeLocalTerms
import Langlands.GaloisCohomology.Local.Arithmetic.Units
import Langlands.GaloisCohomology.Local.Arithmetic.Powers

/-! # A unit whose local symbol with a uniformizer has order `n` -/

noncomputable section

set_option autoImplicit false

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global
open Langlands.KTheory Langlands.ClassFieldTheory.Local Langlands.GaloisCohomology.Local
open ValuativeRel
open GlobalClassFieldTheory.Reciprocity
open scoped NumberField

universe u

namespace Langlands.KazhdanPatterson.KPRankTwoGaussPrime

open KPRankTwoGaussFactor

variable {K : Type u} [Field K] [NumberField K]

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

section Completion

variable (v : FinitePlace K)

theorem discreteLocalValuation_le_iff_norm_le
    (x y : (NumberField.HeightOneSpectrum.adicAbv K v).Completion) :
    discreteLocalValuation _ x ≤ discreteLocalValuation _ y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [← Valuation.vle_iff_le, finitePlaceCompletion_vle_iff]

theorem discreteLocalValuation_lt_iff_norm_lt
    (x y : (NumberField.HeightOneSpectrum.adicAbv K v).Completion) :
    discreteLocalValuation _ x < discreteLocalValuation _ y ↔ ‖x‖ < ‖y‖ := by
  rw [← not_le, ← not_le, discreteLocalValuation_le_iff_norm_le]

theorem discreteLocalValuation_algebraMap_le_iff (a b : K) :
    discreteLocalValuation _
        (algebraMap K (NumberField.HeightOneSpectrum.adicAbv K v).Completion a) ≤
      discreteLocalValuation _
        (algebraMap K (NumberField.HeightOneSpectrum.adicAbv K v).Completion b) ↔
      v.valuation K a ≤ v.valuation K b := by
  rw [discreteLocalValuation_le_iff_norm_le, norm_algebraMap_finitePlaceCompletion,
    norm_algebraMap_finitePlaceCompletion, NumberField.HeightOneSpectrum.adicAbv_def,
    NumberField.HeightOneSpectrum.adicAbv_def, NNReal.coe_le_coe,
    (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le]

theorem discreteLocalValuation_algebraMap_lt_iff (a b : K) :
    discreteLocalValuation _
        (algebraMap K (NumberField.HeightOneSpectrum.adicAbv K v).Completion a) <
      discreteLocalValuation _
        (algebraMap K (NumberField.HeightOneSpectrum.adicAbv K v).Completion b) ↔
      v.valuation K a < v.valuation K b := by
  rw [← not_le, ← not_le, discreteLocalValuation_algebraMap_le_iff]

theorem denseRange_algebraMap_finitePlaceCompletion :
    DenseRange (algebraMap K (NumberField.HeightOneSpectrum.adicAbv K v).Completion) := by
  have hrange : Set.range (algebraMap K (NumberField.HeightOneSpectrum.adicAbv K v).Completion) =
      Set.range ((↑) : WithAbs (NumberField.HeightOneSpectrum.adicAbv K v) →
        (NumberField.HeightOneSpectrum.adicAbv K v).Completion) := by
    ext y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨(WithAbs.equiv (NumberField.HeightOneSpectrum.adicAbv K v)).symm a, rfl⟩
    · rintro ⟨a, rfl⟩
      refine ⟨WithAbs.equiv (NumberField.HeightOneSpectrum.adicAbv K v) a, ?_⟩
      change (((WithAbs.equiv (NumberField.HeightOneSpectrum.adicAbv K v)).symm
        (WithAbs.equiv (NumberField.HeightOneSpectrum.adicAbv K v) a) :
          WithAbs (NumberField.HeightOneSpectrum.adicAbv K v)) :
        (NumberField.HeightOneSpectrum.adicAbv K v).Completion) = _
      rw [(WithAbs.equiv (NumberField.HeightOneSpectrum.adicAbv K v)).symm_apply_apply]
  unfold DenseRange
  rw [hrange]
  exact UniformSpace.Completion.denseRange_coe

/-- Elements of `K` approximate every element of the completion at `v`. -/
theorem exists_algebraMap_sub_lt (x y : (NumberField.HeightOneSpectrum.adicAbv K v).Completion)
    (hy : y ≠ 0) :
    ∃ a : K, discreteLocalValuation _
        (algebraMap K (NumberField.HeightOneSpectrum.adicAbv K v).Completion a - x) <
      discreteLocalValuation _ y := by
  obtain ⟨a, ha⟩ :=
    (denseRange_algebraMap_finitePlaceCompletion v).exists_dist_lt x (norm_pos_iff.mpr hy)
  refine ⟨a, ?_⟩
  rw [discreteLocalValuation_lt_iff_norm_lt, ← dist_eq_norm, dist_comm]
  exact ha

/-- An element of `K` of `v`-adic valuation `exp (-1)` is a uniformizer of the completion. -/
theorem discreteLocalValuation_algebraMap_of_valuation_eq {π : K}
    (hπ : v.valuation K π = WithZero.exp (-1)) :
    discreteLocalValuation _
        (algebraMap K (NumberField.HeightOneSpectrum.adicAbv K v).Completion π) =
      WithZero.exp (-1) := by
  set F := (NumberField.HeightOneSpectrum.adicAbv K v).Completion
  set V := discreteLocalValuation F
  let ϖ := localUniformizer F
  have hϖ : V (ϖ : F) = WithZero.exp (-1) := by
    rw [discreteLocalValuation_of_unit, normalizedUnitOrder_localUniformizer]
  obtain ⟨b, hb⟩ := exists_algebraMap_sub_lt v (ϖ : F) (ϖ : F) ϖ.ne_zero
  have hVb : V (algebraMap K F b) = WithZero.exp (-1) :=
    (Valuation.map_eq_of_sub_lt V hb).trans hϖ
  have hb1 : v.valuation K b < 1 := by
    rw [← map_one (v.valuation K), ← discreteLocalValuation_algebraMap_lt_iff v, hVb, map_one,
      map_one, WithZero.exp_lt_one_iff]
    omega
  have hbπ : v.valuation K b ≤ v.valuation K π := by
    rw [hπ, ← zero_sub, ← lt_exp_iff_le_exp_sub_one, WithZero.exp_zero]
    exact hb1
  have hπ1 : v.valuation K π < 1 := by
    rw [hπ, WithZero.exp_lt_one_iff]
    omega
  apply le_antisymm
  · rw [← zero_sub, ← lt_exp_iff_le_exp_sub_one, WithZero.exp_zero, ← map_one V,
      ← map_one (algebraMap K F), discreteLocalValuation_algebraMap_lt_iff v, map_one]
    exact hπ1
  · rw [← hVb]
    exact (discreteLocalValuation_algebraMap_le_iff v b π).mpr hbπ

end Completion

section LocalField

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem discreteLocalValuation_integerUnitsMap (x : 𝒪[F]ˣ) :
    discreteLocalValuation F (integerUnitsMap F x : F) = 1 := by
  change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
    (valuation F (integerUnitsMap F x : F)) = 1
  rw [valuation_integerUnitsMap, map_one]

/-- The tame Hilbert symbol of a unit congruent to `x` modulo the maximal ideal and a
uniformizer is the residue power of the inverse of the reduction of `x`. -/
theorem hilbertNormResidue_of_sub_lt (hn : (n : 𝓀[F]) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    {x : 𝒪[F]ˣ} {y z : Fˣ}
    (hy : discreteLocalValuation F ((y : F) - (integerUnitsMap F x : F)) < 1)
    (hz : valuationOrder (discreteLocalValuation F) z = 1) :
    hilbertNormResidue hζ y z = tameResiduePower hn hζ (unitsToResidue F x)⁻¹ := by
  let V := discreteLocalValuation F
  have hxV : V (integerUnitsMap F x : F) = 1 := discreteLocalValuation_integerUnitsMap x
  let ofUnit : V.valuationSubring.unitGroup :=
    ⟨integerUnitsMap F x, (Valuation.mem_unitGroup_iff F V _).mpr hxV⟩
  have hprin : V (((y / integerUnitsMap F x : Fˣ) : F) - 1) < 1 := by
    rw [Units.val_div_eq_div_val, div_sub_one (integerUnitsMap F x).ne_zero, map_div₀, hxV,
      div_one]
    exact hy
  have hred : Units.map (discreteResidueEquiv F).toMonoidHom
      (V.valuationSubring.unitGroupToResidueFieldUnits ofUnit) = unitsToResidue F x :=
    Units.ext rfl
  have hsplit : y = integerUnitsMap F x * (y / integerUnitsMap F x) := (mul_div_cancel _ y).symm
  rw [hilbertNormResidue_tame hn hζ y z, hsplit, tameSymbol_mul_left,
    tameSymbol_principalUnit_left V _ _ hprin, mul_one,
    show integerUnitsMap F x = (ofUnit : Fˣ) from rfl,
    tameSymbol_unitGroup_uniformizer V ofUnit z hz, hred, map_inv]

/-- A lift of a generator of the residue units: its residue power has order `n`. -/
theorem exists_tameResiduePower_pow_eq_one_imp_dvd (hn : (n : 𝓀[F]) ≠ 0)
    (hζ : (primitiveRoots n F).Nonempty) :
    ∃ x : 𝒪[F]ˣ, ∀ k : ℕ, tameResiduePower hn hζ (unitsToResidue F x) ^ k = 1 → n ∣ k := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := 𝓀[F]ˣ)
  obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective (R := 𝒪[F]) (g : 𝓀[F])
  have hxu : IsUnit x := (IsLocalRing.residue_ne_zero_iff_isUnit x).mp (hx ▸ g.ne_zero)
  refine ⟨hxu.unit, fun k hk => ?_⟩
  have hb : unitsToResidue F hxu.unit = g :=
    Units.ext (by rw [coe_unitsToResidue, IsUnit.unit_spec, hx])
  rw [hb, ← map_pow] at hk
  have hpow := congrArg rootsOfUnityReduction hk
  rw [rootsOfUnityReduction_tameResiduePower hn hζ, map_one, ← pow_mul] at hpow
  have hdvd := orderOf_dvd_of_pow_eq_one hpow
  rw [hg, Nat.card_units] at hdvd
  obtain ⟨m, hm⟩ := rootDegree_dvd_residueCard_sub_one hn hζ
  have hN : 0 < Nat.card 𝓀[F]ˣ := Nat.card_pos
  rw [Nat.card_units] at hN
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hm
      omega
    · exact h
  rw [hm, Nat.mul_div_cancel_left m (NeZero.pos n)] at hdvd
  exact (Nat.mul_dvd_mul_iff_right hm0).mp hdvd

end LocalField

section Witness

variable {n : ℕ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty)

/-- At a tame finite place, a unit of `K` whose local symbol with an element of valuation
`exp (-1)` has order `n`: its `k`-th power is trivial only when `n ∣ k`. -/
theorem exists_localPairing_pow_eq_one_imp_dvd (v : FinitePlace K)
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) (π : Kˣ)
    (hπ : v.valuation K (π : K) = WithZero.exp (-1)) :
    ∃ a : Kˣ, v.valuation K (a : K) = 1 ∧ ∀ k : ℕ, localPairing hζ v π a ^ k = 1 → n ∣ k := by
  let F := (NumberField.HeightOneSpectrum.adicAbv K v).Completion
  have hn : (n : 𝓀[F]) ≠ 0 := natCast_residue_finitePlaceCompletion_ne_zero v hv
  let ζv := primitiveRoots_finitePlaceCompletion_nonempty hζ v
  obtain ⟨x, hx⟩ := exists_tameResiduePower_pow_eq_one_imp_dvd hn ζv
  have hxV := discreteLocalValuation_integerUnitsMap x
  obtain ⟨a, ha⟩ := exists_algebraMap_sub_lt v (integerUnitsMap F x : F) 1 one_ne_zero
  rw [map_one] at ha
  have haV : discreteLocalValuation F (algebraMap K F a) = 1 :=
    (Valuation.map_eq_of_sub_lt _ (ha.trans_eq hxV.symm)).trans hxV
  have hav : v.valuation K a = 1 := by
    apply le_antisymm
    · rw [← map_one (v.valuation K), ← discreteLocalValuation_algebraMap_le_iff v, haV, map_one,
        map_one]
    · rw [← map_one (v.valuation K), ← discreteLocalValuation_algebraMap_le_iff v, haV, map_one,
        map_one]
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at hav
    exact zero_ne_one hav
  refine ⟨Units.mk0 a ha0, hav, fun k hk => hx k ?_⟩
  let y : Fˣ := mapPlaceUnit (.inl v) (Units.mk0 a ha0)
  let z : Fˣ := mapPlaceUnit (.inl v) π
  have hy : discreteLocalValuation F ((y : F) - (integerUnitsMap F x : F)) < 1 := ha
  have hz : valuationOrder (discreteLocalValuation F) z = 1 := by
    unfold valuationOrder
    change -WithZero.log (discreteLocalValuation F (algebraMap K F (π : K))) = 1
    rw [discreteLocalValuation_algebraMap_of_valuation_eq v hπ, WithZero.log_exp, neg_neg]
  have hlp : localPairing hζ v π (Units.mk0 a ha0) =
      (rootsOfUnityEquivOfRingHom (algebraMap K F) hζ).symm
        (tameResiduePower hn ζv (unitsToResidue F x)⁻¹) := by
    unfold localPairing
    rw [WeilHilbertSymbol.kpNumberFieldPlacePairing_apply]
    change finitePlaceSteinbergSymbol v hζ y z = _
    rw [show finitePlaceSteinbergSymbol v hζ y z =
        (rootsOfUnityEquivOfRingHom (algebraMap K F) hζ).symm
          (hilbertNormResidue ζv y z) from rfl,
      hilbertNormResidue_of_sub_lt hn ζv hy hz]
  rw [hlp, ← map_pow, MulEquiv.map_eq_one_iff, ← map_pow, inv_pow, map_inv, inv_eq_one,
    map_pow] at hk
  exact hk

end Witness

end Langlands.KazhdanPatterson.KPRankTwoGaussPrime
