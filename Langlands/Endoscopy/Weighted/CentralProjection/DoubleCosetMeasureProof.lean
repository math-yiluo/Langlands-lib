import Langlands.Endoscopy.Weighted.CentralProjection.DoubleCosetMeasure
import Langlands.Endoscopy.Weighted.CentralProjection.ClassSumProof

/-! # From double cosets in the Levi to measures on the ambient quotient -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralProjection

open QuotientIntegration MeasureTheory _root_.Topology

universe u v i

private theorem mem_chart_iff {G H : Type*} [Group G] [Group H] {j : H →* G}
    {R T : Subgroup G} {S : Subgroup H} (hT : T ≤ R) {a : R}
    (hs : IsStabilizer j T S a) (r : R) (h : H) :
    Quotient.mk _ (r.val * j h) ∈ Set.range (chart hs) ↔
      ∃ t : T, ∃ b : R.comap j, r.val = t.val * a.val * j b.val := by
  constructor
  · rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with | h x =>
    have ht : r.val * j h * (a.val * j x)⁻¹ ∈ T :=
      QuotientGroup.rightRel_apply.mp (Quotient.exact hq)
    let t : T := ⟨_, ht⟩
    have he : r.val = t.val * a.val * j (x * h⁻¹) := by
      dsimp [t]
      rw [map_mul, map_inv]
      group
    have hb : j (x * h⁻¹) ∈ R := by
      have hh := R.mul_mem (R.inv_mem (R.mul_mem (hT t.property) a.property)) r.property
      rwa [he, inv_mul_cancel_left] at hh
    exact ⟨t, ⟨_, hb⟩, he⟩
  · rintro ⟨t, b, he⟩
    refine ⟨Quotient.mk _ (b.val * h), Quotient.sound ?_⟩
    apply QuotientGroup.rightRel_apply.mpr
    change r.val * j h * (a.val * j (b.val * h))⁻¹ ∈ T
    rw [he, map_mul, ← mul_assoc, mul_assoc t.val a.val, mul_assoc t.val,
      mul_inv_cancel_right]
    exact t.property

theorem doubleCosetMeasure : DoubleCosetMeasureStatement.{u,v,i} := by
  intro G H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j _ hj R T hT gen I _ a hr S hs _ _ _ _ ν ν' D
  have hpart (q : LeftQuotient T) : ∃! i, q ∈ Set.range (chart (hs i)) := by
    induction q using Quotient.inductionOn with | h g =>
    obtain ⟨r, hm, h, rfl⟩ := gen.factor g
    let b : R := ⟨r, hm⟩
    obtain ⟨i, hi, hu⟩ := hr b
    exact ⟨i, (mem_chart_iff hT (hs i) b h).mpr hi, fun k hk =>
      hu k ((mem_chart_iff hT (hs k) b h).mp hk)⟩
  have hm := fun i => matched_chart hj (D i) (hs i)
  refine ⟨hpart, hm, ?_, integral_on_charts (R := fun i => LeftQuotient (S i)) ν'
    (fun i => chart (hs i)) hpart (fun i => ⟨(hm i).1.measurableEmbedding, (hm i).2⟩)⟩
  have huniv : (⋃ i, Set.range (chart (hs i))) = Set.univ :=
    Set.eq_univ_of_forall fun q => Set.mem_iUnion.mpr (hpart q).exists
  have hd : Pairwise (fun i k => Disjoint (Set.range (chart (hs i))) (Set.range (chart (hs k)))) :=
    fun i k h => Set.disjoint_left.mpr fun q hi hk => h ((hpart q).unique hi hk)
  have h := Measure.restrict_iUnion (μ := ν) hd
    (fun i => (hm i).1.measurableEmbedding.measurableSet_range)
  rw [huniv, Measure.restrict_univ, Measure.sum_fintype] at h
  exact h.trans (Finset.sum_congr rfl fun i _ => (hm i).2.symm)

end Langlands.Endoscopy.Weighted.CentralProjection
