import Langlands.BaseChange.CyclicJacquetTableBlockSupport
import Langlands.BaseChange.TwistedCharacter.ExponentGrouping
import Langlands.Representation.Classification.SupercuspidalSupportCharacterTwist
import Mathlib.Algebra.Order.Group.Multiset

/-! # Phase multiplicities in a cyclic Steinberg Jacquet block -/

open scoped BigOperators

noncomputable section

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear Geometric MinimalRepresentativeTables CyclicPrincipalSeriesRowFactorization
open Classification Unramified PadicField.TopologicalData

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] heckeFieldTopology

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

private theorem cuspidalUnramifiedTwist_mul (z w : ℂˣ) (ρ : (T).CuspidalDatum.{max u v, u}) :
    (ρ.characterTwist (unramifiedSmoothCharacter T w)).characterTwist
      (unramifiedSmoothCharacter T z) = ρ.characterTwist (unramifiedSmoothCharacter T (z * w)) := by
  obtain ⟨k, hk, A⟩ := ρ
  have := (T).generalLinearTopologicalGroup k
  let χ (c : ℂˣ) := ((T).unramifiedCharacter c).comp
    (determinant : GeneralLinear k F.Carrier →* F.Carrierˣ)
  have ho (c : ℂˣ) : IsOpen ((χ c).ker : Set (GeneralLinear k F.Carrier)) :=
    ((T).isOpen_ker_unramifiedCharacter c).preimage ((T).generalLinearDeterminant k).continuous
  have hd (c : ℂˣ) : (determinant : GeneralLinear k F.Carrier →* F.Carrierˣ).ker ≤ (χ c).ker :=
    ker_determinant_le_ker_comp ((T).unramifiedCharacter c)
  have hm : χ z * χ w = χ (z * w) := by
    apply MonoidHom.ext
    intro g
    exact DFunLike.congr_fun ((T).unramifiedCharacter_mul z w).symm (determinant g)
  have hz := ho z
  have hw := ho w
  have hzw := isOpen_ker_mul_of_isOpen hz hw
  apply congrArg (CuspidalDatum.mk k hk)
  exact (SupercuspidalClass.twist_twist _ _ hz hw hzw (hd z) (hd w) A).trans
    (SupercuspidalClass.twist_congr hm hzw (ho (z * w)) _ _ A)

/-- An unramified character multiplies the phase of a rank-one cuspidal datum. -/
theorem rankOnePhasedDatum_characterTwist (z w : ℂˣ) (s : ℝ) :
    (rankOnePhasedDatum.{u, v} F w s).characterTwist (unramifiedSmoothCharacter T z) =
      rankOnePhasedDatum.{u, v} F (z * w) s := by
  unfold rankOnePhasedDatum CuspidalDatum.characterTwist
  rw [cuspidalCharacterTwist_twist]
  apply congrArg (CuspidalDatum.twist s)
  exact cuspidalUnramifiedTwist_mul F z w _

private def HasPhase (z : ℂˣ) (ρ : (T).CuspidalDatum.{max u v, u}) : Prop :=
  ∃ s : ℝ, ρ = rankOnePhasedDatum.{u, v} F z s

private theorem hasPhase_rankOnePhasedDatum {z w : ℂˣ} (hz : ‖(z : ℂ)‖ = 1)
    (hw : ‖(w : ℂ)‖ = 1) (s : ℝ) :
    HasPhase.{u, v} F w (rankOnePhasedDatum.{u, v} F z s) ↔ z = w := by
  constructor
  · rintro ⟨t, ht⟩
    exact rankOnePhasedDatum_phase_eq F hz hw ht
  · rintro rfl
    exact ⟨s, rfl⟩

private theorem norm_unit_pow (ζ : ℂˣ) (hz : ‖(ζ : ℂ)‖ = 1) (n : ℕ) :
    ‖((ζ ^ n : ℂˣ) : ℂ)‖ = 1 := by
  change ‖(ζ : ℂ) ^ n‖ = 1
  rw [norm_pow, hz, one_pow]

variable {m r d : ℕ} (h : m + 1 = r * (d + 1)) (ζ : ℂˣ)
  {C : BlockShape (m + 1)} (w : MinimalRepresentatives (rowShape h) C)

set_option hygiene false in
local notation "M" => tableBlockSegmentDatum.{u, v} F h ζ w i

private theorem tableBlockCuspidalContent_eq_sum (i : Fin C.length) :
    (M).multisegment.cuspidalContent = ∑ q, ((M).segments q).cuspidalContent := by
  simp only [Multisegment.cuspidalContent, SegmentProductDatum.multisegment,
    Multiset.map_coe, List.map_ofFn, Multiset.sum_coe, List.sum_ofFn, Function.comp_apply]

private theorem tableBlockSegment_mem (i : Fin C.length) (q : Fin (target w i).length)
    {ρ : (T).CuspidalDatum.{max u v, u}} (hρ : ρ ∈ ((M).segments q).cuspidalContent) :
    HasPhase.{u, v} F (ζ ^ (tableTargetRows h w i q).val.val) ρ := by
  obtain ⟨k, -, hk⟩ := (((M).segments q).mem_cuspidalContent ρ).mp hρ
  rw [← hk]
  exact ⟨_, phasedSteinbergCutSegment_member F _ _ _ _ k⟩

open scoped Classical in
private theorem countP_tableBlockCuspidalContent (i : Fin C.length) (hζ : IsPrimitiveRoot ζ r)
    (hz : ‖(ζ : ℂ)‖ = 1) (j : Fin r) :
    (M).multisegment.cuspidalContent.countP (HasPhase.{u, v} F (ζ ^ j.val)) =
      (tablesEquiv (rowShape h) C w).1 i j := by
  let a : Fin r → ℕ := (tablesEquiv (rowShape h) C w).1 i
  let e := tableTargetRows h w i
  let P := HasPhase.{u, v} F (ζ ^ j.val)
  let count := Multiset.countPAddMonoidHom P
  have hq (q : Fin (target w i).length) :
      count ((M).segments q).cuspidalContent = if (e q).val = j then a j else 0 := by
    have hlen : ((M).segments q).length = a (e q).val :=
      (phasedSteinbergCutSegment_length F _ _ _ ((target w i).positive q) _).trans
        (tableTargetRows_size h w i q)
    simp only [count, Multiset.coe_countPAddMonoidHom]
    split_ifs with he
    · have hL : ((M).segments q).length = a j := hlen.trans (congrArg a he)
      rw [← hL, ← ((M).segments q).card_cuspidalContent]
      apply Multiset.countP_eq_card.mpr
      intro ρ hρ
      have hs := tableBlockSegment_mem F h ζ w i q hρ
      rw [show (tableTargetRows h w i q).val = j from he] at hs
      exact hs
    · apply Multiset.countP_eq_zero.mpr
      intro ρ hρ hP
      obtain ⟨s, hs⟩ := tableBlockSegment_mem F h ζ w i q hρ
      obtain ⟨t, ht⟩ := hP
      apply he
      exact Fin.ext (hζ.pow_inj (e q).val.isLt j.isLt
        (rankOnePhasedDatum_phase_eq F (norm_unit_pow ζ hz _) (norm_unit_pow ζ hz _) (hs.symm.trans ht)))
  change count (M).multisegment.cuspidalContent = a j
  rw [tableBlockCuspidalContent_eq_sum, map_sum]
  have hsum : (∑ q, count ((M).segments q).cuspidalContent) =
      ∑ q : Fin (target w i).length, if (e q).val = j then a j else 0 :=
    Finset.sum_congr rfl fun q _ => hq q
  rw [hsum]
  by_cases hj : 0 < a j
  · let q₀ := e.symm ⟨j, hj⟩
    have hj₀ : (e q₀).val = j := congrArg Subtype.val (e.apply_symm_apply _)
    rw [Finset.sum_eq_single q₀]
    · rw [ite_eq_left hj₀]
    · intro q _ hne
      apply ite_eq_right
      exact fun he => hne (e.injective (Subtype.ext (he.trans hj₀.symm)))
    · simp
  · simp [Nat.eq_zero_of_not_pos hj]

/-- Invariance of a block's support under the primitive determinant twist
forces the cut lengths of that block to be constant across the source rows. -/
def CyclicJacquetTableBlockPhaseStatement (i : Fin C.length) : Prop :=
  IsPrimitiveRoot ζ r → ‖(ζ : ℂ)‖ = 1 →
  (M).multisegment.cuspidalContent.map
    (CuspidalDatum.characterTwist (unramifiedSmoothCharacter T ζ)) =
      (M).multisegment.cuspidalContent →
  ∀ j k : Fin r, (tablesEquiv (rowShape h) C w).1 i j = (tablesEquiv (rowShape h) C w).1 i k

set_option maxHeartbeats 1800000 in
theorem cyclicJacquetTableBlockPhase (i : Fin C.length) :
    CyclicJacquetTableBlockPhaseStatement.{u, v} F h ζ w i := by
  classical
  intro hprim hz hfixed j k
  let a : Fin r → ℕ := (tablesEquiv (rowShape h) C w).1 i
  let S := (M).multisegment.cuspidalContent
  change S.map (CuspidalDatum.characterTwist (unramifiedSmoothCharacter T ζ)) = S at hfixed
  have hr : 0 < r := by
    by_contra! hnr
    have : r = 0 := by omega
    simp [this] at h
  have hstep (n : ℕ) (hn : n + 1 < r) :
      a ⟨n + 1, hn⟩ = a ⟨n, by omega⟩ := by
    let l : Fin r := ⟨n, by omega⟩
    let l' : Fin r := ⟨n + 1, hn⟩
    have hp : ζ ^ l'.val = ζ * ζ ^ l.val := pow_succ' ζ n
    calc
      a l' = S.countP (HasPhase.{u, v} F (ζ ^ l'.val)) :=
        (countP_tableBlockCuspidalContent F h ζ w i hprim hz l').symm
      _ = S.countP (HasPhase.{u, v} F (ζ ^ l.val)) := by
        conv_lhs => rw [← hfixed, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
        apply Multiset.countP_congr rfl
        intro ρ hρ
        change ρ ∈ (M).multisegment.cuspidalContent at hρ
        rw [tableBlockCuspidalContent_eq_sum F h ζ w i, Multiset.mem_sum] at hρ
        obtain ⟨q, -, hq⟩ := hρ
        obtain ⟨s, hs⟩ := tableBlockSegment_mem F h ζ w i q hq
        let b := (tableTargetRows h w i q).val
        have hm : ‖((ζ * ζ ^ b.val : ℂˣ) : ℂ)‖ = 1 := by
          rw [← pow_succ', norm_unit_pow ζ hz]
        apply propext
        rw [hs, rankOnePhasedDatum_characterTwist,
          hasPhase_rankOnePhasedDatum F hm (norm_unit_pow ζ hz _),
          hasPhase_rankOnePhasedDatum F (norm_unit_pow ζ hz _) (norm_unit_pow ζ hz _),
          hp, mul_left_cancel_iff]
      _ = a l := countP_tableBlockCuspidalContent F h ζ w i hprim hz l
  have hzero (n : ℕ) (hn : n < r) : a ⟨n, hn⟩ = a ⟨0, hr⟩ := by
    induction n with
    | zero => rfl
    | succ n ih => exact (hstep n hn).trans (ih (by omega))
  exact (hzero j.val j.isLt).trans (hzero k.val k.isLt).symm

end Langlands.BaseChange.CyclicJacquetTableRefinement
