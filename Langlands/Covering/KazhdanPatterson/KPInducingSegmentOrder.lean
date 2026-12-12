import Langlands.Covering.KazhdanPatterson.KPMultisegmentEndpointOrder
import Langlands.Covering.KazhdanPatterson.KPSegmentPrecedenceDuality
import Langlands.Covering.KazhdanPatterson.KPSegmentDegree
import Langlands.Covering.KazhdanPatterson.KPMultisegmentDualOrdering

/-! # Ordering dual segments by normalized scalar norms -/

noncomputable section

namespace Langlands.KazhdanPatterson.InducingScalar

open Classical KPCuspidalSegment
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "G" => (fun r : ℕ => CentralTwoCocycle.pointwiseMul (K r) (determinantTwist H c))
private abbrev Segment := KPCuspidalSegment.{u,u} hn hA K H c D ε
local notation "Seg" => (Segment (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε))
local notation "DualSeg" => (Segment (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε.inverse))

/-- Squared geometric mean of the twisted member norms. -/
def weight (a : Fˣ) (t : ℝ) (Δ : Seg) : ℝ :=
  (t ^ Δ.val.rank) ^ 2 * (segmentFirstMemberNorm a Δ * segmentLastMemberNorm a Δ)

omit [NeZero n] in
theorem weight_nonneg (a : Fˣ) (t : ℝ) (Δ : Seg) : 0 ≤ weight a t Δ :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

private theorem pair (x y e s i j k : ℝ) (hy : 0 < y) (hi : i + j = k) :
    x * y ^ (e * (s + i)) * (x * y ^ (e * (s + j))) =
      x * y ^ (e * (s + 0)) * (x * y ^ (e * (s + k))) := by
  conv_lhs => rw [mul_mul_mul_comm, ← Real.rpow_add hy]
  conv_rhs => rw [mul_mul_mul_comm, ← Real.rpow_add hy]
  congr 2
  linear_combination e * hi

set_option maxHeartbeats 600000 in
theorem weight_pow (a : Fˣ) (t : ℝ) (Δ : Seg) :
    weight a t Δ ^ Δ.val.length = (t ^ Δ.val.degree * ‖segmentScalarProduct a Δ‖) ^ 2 := by
  let f (i : ℕ) := ‖scalarPowerClassValue G D n a (Δ.memberClass i)‖
  have he (i : Fin Δ.val.length) : f i * f i.rev = f 0 * f (Δ.val.length - 1) := by
    have hi : (i : ℝ) + (i.rev.val : ℝ) = ((Δ.val.length - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show i.val + i.rev.val = Δ.val.length - 1 by rw [Fin.val_rev]; omega)
    have hp := pow_pos ((LocalField.residueNormalizedAbsoluteValue F).pos_iff.mpr a.ne_zero)
      (n * Δ.val.rank)
    simp only [f, norm_memberScalarValue, Nat.cast_zero]
    exact pair _ _ _ _ _ _ _ hp hi
  have hrev : (∏ i : Fin Δ.val.length, f i) = ∏ i : Fin Δ.val.length, f i.rev :=
    (Equiv.prod_comp Fin.revPerm (fun i : Fin Δ.val.length => f i)).symm
  have hs : (segmentFirstMemberNorm a Δ * segmentLastMemberNorm a Δ) ^ Δ.val.length =
      ‖segmentScalarProduct a Δ‖ ^ 2 := by
    rw [segmentScalarProduct, norm_prod, sq]
    change (f 0 * f (Δ.val.length - 1)) ^ Δ.val.length =
      (∏ i : Fin Δ.val.length, f i) * (∏ i : Fin Δ.val.length, f i)
    conv_rhs => rhs; rw [hrev]
    rw [← Finset.prod_mul_distrib]
    simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [weight, mul_pow, hs, mul_pow, KPSegment.degree, ← pow_mul, ← pow_mul, ← pow_mul]
  ring

private theorem weight_lt_of_precedence
    (hExp : ∀ (Δ Δ' : Seg) (hr : Δ.val.rank = Δ'.val.rank),
      Δ.IsBaseWeaklyEquivalent Δ' hr → Δ.val.exponent = Δ'.val.exponent)
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    (t : ℝ) (ht : 0 < t) {Δ Ξ : Seg} (h : Δ.WeaklyPrecedes Ξ) : weight a t Ξ < weight a t Δ := by
  have hf := segmentFirstMemberNorm_lt_of_weaklyPrecedes hExp a ha h
  have hl := segmentLastMemberNorm_lt_of_weaklyPrecedes hExp a ha h
  have hr : Δ.val.rank = Ξ.val.rank := by
    obtain ⟨A, ⟨P, Q, hr, hp, hq, -⟩, ⟨-, -, U, hu⟩, -⟩ := h
    have h₁ : A.val.support ⊆ U.val.support := hu.symm ▸ Set.subset_union_left
    have h₂ : Ξ.val.support ⊆ U.val.support := hu.symm ▸ Set.subset_union_right
    exact (KPSegment.rank_eq_of_support_subset hp.ge).trans (hr.trans
      ((KPSegment.rank_eq_of_support_subset hq.le).trans
        ((KPSegment.rank_eq_of_support_subset h₁).trans (KPSegment.rank_eq_of_support_subset h₂).symm)))
  rw [weight, weight, hr]
  apply mul_lt_mul_of_pos_left _ (pow_pos (pow_pos ht _) _)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hf.le (norm_nonneg _))
    (mul_lt_mul_of_pos_left hl (lt_of_le_of_lt (norm_nonneg _) hf))

/-- A permitted ordering whose pointwise dual has decreasing weights. -/
theorem exists_order (hu : KPReducibilityExponentUnique hn hA K H c D ε)
    (hExp : ∀ (Δ Δ' : DualSeg) (hr : Δ.val.rank = Δ'.val.rank),
      Δ.IsBaseWeaklyEquivalent Δ' hr → Δ.val.exponent = Δ'.val.exponent)
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    (t : ℝ) (ht : 0 < t) (m : KPMultisegment.{u,u} hn hA K H c D ε) {r : ℕ} (hmr : m.degree = r) :
    ∃ d : KPMultisegmentOrdering.{u,u} hn hA K H c D ε r,
      d.multisegment = m ∧ d.IsPrecedenceOrdered ∧
      Antitone (fun i => weight a t (d.contragredient.segments i)) := by
  subst r
  let R : Seg → Seg → Prop := fun Δ Ξ => weight a t Ξ.contragredient ≤ weight a t Δ.contragredient
  let : Std.Total R := ⟨fun _ _ => le_total _ _⟩
  let : IsTrans Seg R := ⟨fun _ _ _ h h' => le_trans h' h⟩
  let l := List.mergeSort m.toList (R · ·)
  have hm : (l : Multiset Seg) = m :=
    (Multiset.coe_eq_coe.mpr (List.mergeSort_perm _ _)).trans (Multiset.coe_toList m)
  have hsorted : l.Pairwise R := List.pairwise_mergeSort' R m.toList
  have hsum : ∑ i : Fin l.length, (l.get i).val.degree = m.degree := by
    rw [← hm]
    have h := congrArg List.sum (List.ofFn_getElem_eq_map l (fun Δ => Δ.val.degree))
    simpa only [KPMultisegment.degree, Multiset.map_coe, Multiset.sum_coe, List.sum_ofFn,
      List.get_eq_getElem] using h
  let d : KPMultisegmentOrdering.{u,u} hn hA K H c D ε m.degree := ⟨l.length, l.get, hsum⟩
  refine ⟨d, ?_, ?_, ?_⟩
  · change (List.ofFn l.get : Multiset Seg) = m
    rw [List.ofFn_get, hm]
  · intro i j hij hp
    exact (not_lt_of_ge (show weight a t (d.segments j).contragredient ≤
      weight a t (d.segments i).contragredient from hsorted.rel_get_of_lt hij))
        (weight_lt_of_precedence hExp a ha t ht (hp.contragredient hu))
  · intro i j hij
    rcases hij.eq_or_lt with rfl | h
    · exact le_rfl
    · exact hsorted.rel_get_of_lt h

end Langlands.KazhdanPatterson.InducingScalar
