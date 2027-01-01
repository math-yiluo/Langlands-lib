import Langlands.Global.TorusIdealSum
import Langlands.Global.WeightedIdealCountProof

/-! # Counting the terms of a rational torus sum -/

noncomputable section

open NumberField NumberField.mixedEmbedding Module Metric
open scoped nonZeroDivisors Pointwise Classical

namespace Langlands.Global.IdealCount

universe u v w

private theorem zero_outside {L : Type u} [Field L] [NumberField L] {r x : ℝ}
    (hr : r < 1) (hx : 0 < x) :
    (0 : mixedSpace L) ∉ x • closedBall (1 : mixedSpace L) r := by
  rintro ⟨z, hz, h⟩
  have hz0 := (smul_eq_zero.mp h).resolve_left hx.ne'
  have ho : ‖(1 : mixedSpace L)‖ = 1 := by
    rw [norm_eq_sup'_normAtPlace]
    simp
  rw [hz0, mem_closedBall, dist_zero_left, ho] at hz
  exact hr.not_ge hz

private theorem lattice_finite {L : Type u} [Field L] [NumberField L]
    (I : (FractionalIdeal (𝓞 L)⁰ L)ˣ) (r : ℝ) {x : ℝ} (hx : 0 < x) :
    Finite (x • closedBall (1 : mixedSpace L) r ∩ idealLattice L I : Set (mixedSpace L)) := by
  apply Set.Finite.to_subtype
  rw [smul_closedBall' hx.ne']
  let A := idealLattice L I
  change ((_ : Set (mixedSpace L)) ∩ A.toAddSubgroup).Finite
  have : DiscreteTopology A.toAddSubgroup := (inferInstance : DiscreteTopology A)
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
    Metric.isBounded_closedBall inferInstance

variable {ι : Type v} [Fintype ι] {K : ι → Type u} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
  {r x : ι → ℝ}

private theorem hasSum_one_box (hr : ∀ i, r i < 1) (hx : ∀ i, 0 < x i)
    (I : ∀ i, (FractionalIdeal (𝓞 (K i))⁰ (K i))ˣ) (b : ℝ) :
    HasSum (fun t : ∀ i, (K i)ˣ =>
      if (∀ i, mixedEmbedding (K i) (t i) ∈ x i • closedBall (1 : mixedSpace (K i)) (r i)) ∧
         (∀ i, (t i).val ∈ (I i).val) then b / ∏ i, x i ^ finrank ℚ (K i) else 0)
      (b * ∏ i, count (I i) (r i) (x i)) := by
  let S : Set (∀ i, (K i)ˣ) := {t |
      (∀ i, mixedEmbedding (K i) (t i) ∈ x i • closedBall (1 : mixedSpace (K i)) (r i)) ∧
      (∀ i, (t i).val ∈ (I i).val)}
  let A (i : ι) : Set (mixedSpace (K i)) :=
    x i • closedBall (1 : mixedSpace (K i)) (r i) ∩ idealLattice (K i) (I i)
  let f : S → ∀ i, A i := fun t i =>
    ⟨mixedEmbedding (K i) (t.val i), t.property.1 i,
      (mem_idealLattice _ _).mpr ⟨_, t.property.2 i, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro s t h
      exact Subtype.ext (funext fun i => Units.ext (mixedEmbedding_injective (K i)
        (congrArg Subtype.val (congrFun h i))))
    · intro z
      have hu (i : ι) : ∃ t : (K i)ˣ, t.val ∈ (I i).val ∧ mixedEmbedding (K i) t = (z i).val := by
        obtain ⟨y, hy, he⟩ := (mem_idealLattice _ _).mp (z i).property.2
        have hy0 : y ≠ 0 := by
          intro h
          apply zero_outside (L := K i) (hr i) (hx i)
          rw [h, map_zero] at he
          rw [he]
          exact (z i).property.1
        exact ⟨Units.mk0 y hy0, hy, he⟩
      choose t ht he using hu
      exact ⟨⟨t, fun i => (he i).symm ▸ (z i).property.1, ht⟩, funext fun i => Subtype.ext (he i)⟩
  have hA : ∀ i, Finite (A i) := fun i => lattice_finite _ _ (hx i)
  have : Finite S := Finite.of_injective f hf.1
  let : Fintype S := Fintype.ofFinite S
  have hc : Nat.card S = ∏ i, Nat.card (A i) := by
    rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_pi]
  let D := ∏ i, x i ^ finrank ℚ (K i)
  have hs : HasSum (S.indicator (fun _ => b / D)) (b * ∏ i, count (I i) (r i) (x i)) := by
    rw [← hasSum_subtype_iff_indicator]
    convert hasSum_fintype (fun _ : S => b / D) using 1
    · rfl
    change b * (∏ i, (Nat.card (A i) : ℝ) / x i ^ finrank ℚ (K i)) = _
    rw [Finset.prod_div_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, hc, Nat.cast_prod, ← mul_div_assoc, ← mul_div_assoc, mul_comm b]
  apply hs.congr_fun
  intro t
  simp only [Set.indicator, S, Set.mem_ofPred_eq, D]

private theorem summable_weighted_boxes (hr : ∀ i, r i < 1) (hx : ∀ i, 0 < x i)
    {α : Type w} (I : α → ∀ i, (FractionalIdeal (𝓞 (K i))⁰ (K i))ˣ) (c : α → ℝ)
    (hc : Summable (fun a => c a * ∏ i, mass (I a i))) :
    Summable (fun a => ‖c a‖ * ∏ i, count (I a i) (r i) (x i)) := by
  let C := ∏ i, (9 : ℝ) ^ finrank ℚ (K i)
  have hnn (a : α) (i : ι) : 0 ≤ count (I a i) (r i) (x i) :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (hx i).le _)
  apply Summable.of_nonneg_of_le
    (fun a => mul_nonneg (norm_nonneg (c a)) (Finset.prod_nonneg fun i _ => hnn a i)) _
    (hc.norm.mul_left C)
  intro a
  rw [norm_mul, mul_left_comm C, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold C
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => hnn a i) fun i _ => ?_
  exact (count_le _ (hr i) (hx i)).trans
    (mul_le_mul_of_nonneg_left (Real.le_norm_self _) (by positivity))

/-- Rational torus summation for a signed ideal expansion. -/
theorem torusIdealSum : TorusIdealSumStatement.{u,v,w} := by
  intro ι _ K _ _ r x hr hx α I c hc
  let D := ∏ i, x i ^ finrank ℚ (K i)
  have hD : 0 < D := Finset.prod_pos fun i _ => pow_pos (hx i) _
  let W (t : ∀ i, (K i)ˣ) := ∀ i, mixedEmbedding (K i) (t i) ∈
    x i • closedBall (1 : mixedSpace (K i)) (r i)
  let B (a : α) (t : ∀ i, (K i)ˣ) := ∀ i, (t i).val ∈ (I a i).val
  let f (a : α) (t : ∀ i, (K i)ˣ) := if W t ∧ B a t then c a / D else 0
  have hs (a : α) : HasSum (fun t => ‖f a t‖) (‖c a‖ * ∏ i, count (I a i) (r i) (x i)) := by
    refine (hasSum_one_box hr hx (I a) ‖c a‖).congr_fun fun t => ?_
    change ‖f a t‖ = if W t ∧ B a t then ‖c a‖ / D else 0
    unfold f
    split <;> simp [norm_div, Real.norm_of_nonneg hD.le]
  have hf : Summable (Function.uncurry f) := by
    apply Summable.of_norm
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun a => (hs a).summable, ?_⟩
    exact (summable_weighted_boxes hr hx I c hc).congr (fun a => (hs a).tsum_eq.symm)
  have he : (∑' t, ∑' a, f a t) = ∑' a, c a * ∏ i, count (I a i) (r i) (x i) := by
    rw [hf.tsum_comm]
    exact tsum_congr fun a => (hasSum_one_box hr hx (I a) (c a)).tsum_eq
  rw [← he]
  refine hf.prod_symm.prod.hasSum.congr_fun fun t => ?_
  change (if W t then idealProfile I c t / D else 0) = ∑' a, f a t
  by_cases h : W t
  · rw [ite_eq_left h, idealProfile, ← tsum_div_const]
    apply tsum_congr
    intro a
    by_cases h' : B a t <;> unfold B at h' <;> simp [f, B, h, h']
  · simp [f, h]

end Langlands.Global.IdealCount
