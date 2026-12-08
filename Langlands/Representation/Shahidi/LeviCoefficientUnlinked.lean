import Langlands.Representation.Classification.SegmentLinkageOrientationProof
import Langlands.Representation.Classification.CuspidalScalarNorm
import Mathlib.Analysis.Real.Cardinality

/-! # Unlinked segment families under opposite determinant twists -/

namespace Langlands.Classification

open PadicField.TopologicalData

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

private theorem base_eq_twist_of_opposite_linked (Δ Γ : T.Segment.{uV, uF}) (s : ℝ)
    (h : (Δ.twist (s / 2)).IsLinked (Γ.twist (-(s / 2)))) :
    ∃ k : ℤ, Γ.base = Δ.base.twist (s + (k : ℝ)) := by
  rcases h.precedes_or_precedes with h' | h'
  · obtain ⟨k, _, hk⟩ := h'.2
    change Γ.base.twist (-(s / 2)) = (Δ.base.twist (s / 2)).twist (k : ℝ) at hk
    have he := congrArg (fun ρ : T.CuspidalDatum.{uV, uF} => ρ.twist (s / 2)) hk
    simp only [CuspidalDatum.twist_twist, add_neg_cancel, CuspidalDatum.twist_zero] at he
    refine ⟨k, he.trans ?_⟩
    congr 1
    push_cast
    ring
  · obtain ⟨k, _, hk⟩ := h'.2
    change Δ.base.twist (s / 2) = (Γ.base.twist (-(s / 2))).twist (k : ℝ) at hk
    have he := congrArg (fun ρ : T.CuspidalDatum.{uV, uF} => ρ.twist (s / 2 - k)) hk
    simp only [CuspidalDatum.twist_twist] at he
    rw [show s / 2 - (k : ℝ) + ((k : ℝ) + -(s / 2)) = 0 by ring,
      CuspidalDatum.twist_zero] at he
    refine ⟨-(k : ℤ), he.symm.trans ?_⟩
    congr 1
    push_cast
    ring

private theorem countable_opposite_linked (Δ Γ : T.Segment.{uV, uF}) :
    {s : ℝ | (Δ.twist (s / 2)).IsLinked (Γ.twist (-(s / 2)))}.Countable := by
  by_cases h : ∃ t : ℝ, Γ.base = Δ.base.twist t
  · obtain ⟨t, ht⟩ := h
    refine (Set.countable_range (fun k : ℤ => t - (k : ℝ))).mono ?_
    intro s hs
    obtain ⟨k, hk⟩ := base_eq_twist_of_opposite_linked T Δ Γ s hs
    have he : t = s + (k : ℝ) :=
      Δ.base.strictAnti_scalarUniformizerNorm_twist.injective
        (congrArg (fun ρ : T.CuspidalDatum.{uV, uF} => ρ.scalarUniformizerNorm) (ht.symm.trans hk))
    exact ⟨k, by linarith⟩
  · refine Set.countable_empty.mono ?_
    intro s hs
    obtain ⟨k, hk⟩ := base_eq_twist_of_opposite_linked T Δ Γ s hs
    exact (h ⟨_, hk⟩).elim

/-- Two countable families of segments can be twisted in opposite directions,
at a parameter beyond a prescribed real threshold, with no cross linkage. -/
theorem exists_oppositeTwists_unlinked {I J : Type*} [Countable I] [Countable J]
    (Δ : I → T.Segment.{uV, uF}) (Γ : J → T.Segment.{uV, uF}) (c : ℝ) :
    ∃ s : ℝ, c < s ∧ ∀ i j, ¬ ((Δ i).twist (s / 2)).IsLinked ((Γ j).twist (-(s / 2))) := by
  by_contra! h
  let E := ⋃ i, ⋃ j, {s : ℝ | ((Δ i).twist (s / 2)).IsLinked ((Γ j).twist (-(s / 2)))}
  have hE : E.Countable := Set.countable_iUnion fun i =>
    Set.countable_iUnion fun j => countable_opposite_linked T (Δ i) (Γ j)
  let e (x : ℝ) := c + Real.exp x
  have hinj : Function.Injective e :=
    fun _ _ he => Real.exp_injective (add_left_cancel he)
  have hcover : (Set.univ : Set ℝ) ⊆ e ⁻¹' E := by
    intro x _
    have hx : c < e x := lt_add_of_pos_right _ (Real.exp_pos _)
    obtain ⟨i, j, hij⟩ := h (e x) hx
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, hij⟩⟩
  exact Cardinal.not_countable_real ((hE.preimage hinj).mono hcover)

end Langlands.Classification
