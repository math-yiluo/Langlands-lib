import Langlands.Endoscopy.Weighted.RootCoefficientInduction
import Langlands.Endoscopy.Weighted.RootRefinementProof

/-! # Induction of refined coefficients under restriction of roots

In each subgroup the retained roots form a disjoint union of the sets of
multiples of its first roots. Summation over this partition converts the
comparison of orders into a triangular expansion on the target roots.
-/

open Classical

namespace Langlands.Endoscopy.Weighted.Unramified

universe t e f

private theorem aboveTrans {B K : Type} [Fintype B] {D : RootMultiples B K}
    {b c d : B} (hc : c ∈ D.above b) (hd : d ∈ D.above c) : d ∈ D.above b := by
  simp only [RootMultiples.above, Finset.mem_filter, Finset.mem_univ, true_and] at hc hd ⊢
  exact ⟨hd.1.trans hc.1, dvd_trans hc.2 hd.2⟩

/-- Minimize degree among retained divisors. Two first divisors of the same
root have the same direction, so the injectivity hypothesis identifies them. -/
private theorem firstPartition {A B J K : Type} [Fintype A] [Fintype B]
    (D : RootMultiples B K) (E : RootMultiples A J) (p : B → A)
    (hp : ∀ b c, c ∈ D.above b → p c ∈ E.above (p b))
    (hi : ∀ a, Set.InjOn D.ray ↑(D.firstOver E p a)) (a : A) (c : B) :
    p c ∈ E.above a ↔ ∃! b : ↥(D.firstOver E p a), c ∈ D.above b.val := by
  constructor
  · intro hc
    let S := Finset.univ.filter fun b => p b ∈ E.above a ∧ c ∈ D.above b
    have hcS : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, by simp [RootMultiples.above]⟩
    obtain ⟨b, hb, hmin⟩ := S.exists_min_image D.degree ⟨c, hcS⟩
    obtain ⟨hpb, hbc⟩ := (Finset.mem_filter.mp hb).2
    have hb' : b ∈ D.firstOver E p a := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpb, ?_⟩
      intro d hd hdb
      have hdS : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, aboveTrans hdb hbc⟩
      obtain ⟨hr, hdiv⟩ := (Finset.mem_filter.mp hdb).2
      exact D.inj d b hr.symm (le_antisymm (Nat.le_of_dvd (D.pos b) hdiv) (hmin _ hdS))
    refine ⟨⟨b, hb'⟩, hbc, ?_⟩
    intro d hd
    exact Subtype.ext (hi a d.property hb'
      ((Finset.mem_filter.mp hd).2.1.symm.trans (Finset.mem_filter.mp hbc).2.1))
  · rintro ⟨b, hb, _⟩
    exact aboveTrans (Finset.mem_filter.mp b.property).2.1 (hp b.val c hb)

/-- Regroup the sum over the first roots and their multiples by exact restriction. -/
private theorem sumByFirst {A B J K : Type} [Fintype A] [Fintype B]
    (D : RootMultiples B K) (E : RootMultiples A J) (p : B → A) (a : A)
    (hp : ∀ b c, c ∈ D.above b → p c ∈ E.above (p b))
    (h : ∀ c, p c ∈ E.above a ↔ ∃! b : ↥(D.firstOver E p a), c ∈ D.above b.val)
    {V : Type e} [AddCommGroup V] (v : B → V) :
    ∑ b : ↥(D.firstOver E p a), ∑ c ∈ D.above b.val, v c =
      ∑ x ∈ E.above a, rootSum p v x := by
  have retained (b : ↥(D.firstOver E p a)) (c : B) (hc : c ∈ D.above b.val) :
      p c ∈ E.above a :=
    aboveTrans (Finset.mem_filter.mp b.property).2.1 (hp b.val c hc)
  unfold rootSum
  rw [Finset.sum_fiberwise_eq_sum_filter Finset.univ (E.above a) p v,
    ← Finset.sum_biUnion (s := Finset.univ) (t := fun b : ↥(D.firstOver E p a) => D.above b.val) ?_]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨b, hb⟩ => retained b c hb, fun hc => ((h c).mp hc).exists⟩
  · intro b _ d _ hne
    refine Finset.disjoint_left.mpr fun c hbc hdc => ?_
    exact hne (((h c).mp (retained b c hbc)).unique hbc hdc)

/-- The projected fiber sums give the refined coefficients of the induced orbit
at all target roots, including divisible roots. -/
theorem rootCoefficientInduction : RootCoefficientInductionStatement.{t,e,f} := by
  intro A B J K _ _ _ _ D E p hp hi
  have part := firstPartition D E p hp hi
  refine ⟨part, ?_⟩
  intro F _ _ _ _ _ W _ _ V _ _ π Y ρ X σ hρ hσ h
  have hY := ((rootRefinement.{t,e,f,0} D Y).2 ρ hρ).1
  apply (rootRefinement.{t,e,e,0} E X).1.unique hσ
  intro a
  have hX : X a = ∑ x ∈ E.above a, rootSum p (π ∘ ρ) x := by
    obtain ⟨I, Λ, fi, α, m, n, wt, hα, hsep, hm, hn, hw, hv⟩ := h a
    have hx := (rootOrders.{t,e} (F := F) α m (fun _ : ↥(D.firstOver E p a) => ()) n
      hα hsep hm hn).2 (fun _ => X a) (fun b => π (Y b.val)) wt hw hv ()
    rw [← sumByFirst D E p a hp (part a)]
    simpa only [Finset.filter_true, hY, map_sum, Function.comp_apply] using hx
  have ha : a ∈ E.above a := by simp [RootMultiples.above]
  exact eq_sub_iff_add_eq.mpr ((Finset.add_sum_erase _ _ ha).trans hX.symm)

end Langlands.Endoscopy.Weighted.Unramified
