import Langlands.Covering.KazhdanPatterson.KPFixedCentreWeightedRow

/-! # Varying the extra regular place in a common spectrum -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis Filter
open scoped Classical

variable {I P : Type} {G : P → Type} [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {U : Option I → P → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]

/-- Outside the auxiliary set and the finite set of free tests, the
comparison fixes all local types except at the regular place `w`. The
auxiliary tests may depend on the free set. One selects the source types,
and each missed type can be detected by a test vanishing on the source. -/
def HasKPMovingRegularComparison (r : ℕ) (B : Finset P) (L : P → I → Prop)
    (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v)) : Prop :=
  ∀ T : Finset P, Disjoint T B →
    ∃ (w : P) (l : Option I → ℕ) (m : Option I → Multiset (Fin (r + 1) → ℂˣ)),
      w ∉ T ∧ w ∉ B ∧ (m none).card ≠ 0 ∧
      (∃ n : ℕ, 0 < n ∧ ∀ i, (m i).card ≤ n) ∧
      (∀ i, L w i → (m (some i)).card = (m none).card) ∧
      let out := fun i => ∀ v, v ∉ T → v ∉ B → v ≠ w → L v i
      let row := fun A : Option I → Prop => HasKPRegularProductComparison l m A
        (fun v : T => μ v.val) (fun i (v : T) => π i v.val) (fun i v => hπ i v.val)
      ∃ A : Option I → Prop, row A ∧ A none ∧ (∀ i, A (some i) → ∀ v ∈ B, L v i) ∧
        ∀ i, out i → ¬ A (some i) → ∃ A' : Option I → Prop, row A' ∧ ¬ A' none ∧ A' (some i)

namespace HasKPMovingRegularComparison

variable {r : ℕ} {B : Finset P} {L : P → I → Prop}
    {μ : ∀ v, Measure (G v)} [∀ v, (μ v).IsHaarMeasure]
    {π : ∀ i v, Representation ℂ (G v) (U i v)} {hπ : ∀ i v, IsAdmissible (π i v)}

/-- Every member already matching outside the free and auxiliary sets is
the only possible such member, and matches at the remaining places. -/
theorem at_free_set (h : HasKPMovingRegularComparison r B L μ π hπ)
    (hi : ∀ i v, (π i v).IsIrreducible)
    (hl : ∀ i v, v ∉ B → Nonempty ((π (some i) v).Equiv (π none v)) → L v i)
    (T : Finset P) (hT : Disjoint T B) (i : I) (hout : ∀ v, v ∉ T → v ∉ B → L v i) :
    (∀ v, L v i) ∧ ∀ j, (∀ v, v ∉ T → v ∉ B → L v j) → j = i := by
  obtain ⟨w, l, m, hw, hw', hn, ⟨n, hn', hm⟩, hcard, A, ha, ha0, haux, hmiss⟩ := h T hT
  let c (D : Option I → Prop) (j : Option I) := if D j then (m j).card else 0
  have hirr (j : Option I) (v : T) := hi j v.val
  have hfull (j : I) (hj : ∀ v, v ∉ T → v ∉ B → L v j) : c A (some j) = c A none := by
    have he := hcard j (hj w hw hw')
    have hAj : A (some j) := by
      by_contra hno
      obtain ⟨D, hd, hd0, hdj⟩ := hmiss j (fun v hv hv' _ => hj v hv hv') hno
      have hs := ((hd.weightedRow hn' hm).recover hirr).2
      have hle := le_hasSum hs j (fun k _ => Nat.cast_nonneg _)
      simp only [ite_eq_left hdj, ite_eq_right hd0, he, Nat.cast_zero] at hle
      exact (not_lt_of_ge hle) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    simp only [c, ite_eq_left ha0, ite_eq_left hAj, he]
  have hpos (j : I) (hj : ∀ v, v ∉ T → v ∉ B → L v j) : c A (some j) ≠ 0 := by
    rw [hfull j hj]
    simpa [c, ha0] using hn
  have hrow := ha.weightedRow hn' hm
  refine ⟨?_, fun j hj => hrow.unique_of_full_weight hirr (hfull i hout) (hpos j hj)⟩
  intro v
  by_cases hv : v ∈ B
  · have hAi : A (some i) := by
      by_contra hno
      exact hpos i hout (by simp [c, hno])
    exact haux i hAi v hv
  by_cases ht : v ∈ T
  · exact hl i v hv ((hrow.recover hirr).1 i (hpos i hout) ⟨v, ht⟩)
  exact hout v ht hv

/-- In a common family of almost-everywhere matches there is exactly one
member, and it matches everywhere. The extra place may vary with `T`. -/
theorem single (h : HasKPMovingRegularComparison r B L μ π hπ)
    (hi : ∀ i v, (π i v).IsIrreducible)
    (hl : ∀ i v, v ∉ B → Nonempty ((π (some i) v).Equiv (π none v)) → L v i)
    (hae : ∀ i, ∀ᶠ v in cofinite, L v i) :
    ∃ i : I, (∀ v, L v i) ∧ ∀ j, j = i := by
  obtain ⟨w, l, m, _, _, hn, ⟨n, hn', hm⟩, _, A, ha, ha0, _, _⟩ := h ∅ (by simp)
  obtain ⟨i, _, _⟩ := (ha.weightedRow hn' hm).exists_contributor (fun j v => hi j v.val)
    (by simpa [ha0] using hn)
  have free (j : I) : ∃ T : Finset P, Disjoint T B ∧ ∀ v, v ∉ T → v ∉ B → L v j := by
    have hf := eventually_cofinite.mp (hae j)
    refine ⟨hf.toFinset \ B, Finset.sdiff_disjoint, fun v hv hv' => ?_⟩
    by_contra hn
    exact hv (Finset.mem_sdiff.mpr ⟨hf.mem_toFinset.mpr hn, hv'⟩)
  obtain ⟨T, ht, hout⟩ := free i
  have hall := (h.at_free_set hi hl T ht i hout).1
  refine ⟨i, hall, fun j => ?_⟩
  obtain ⟨T', ht', hj⟩ := free j
  exact (h.at_free_set hi hl T' ht' i (fun v _ _ => hall v)).2 j hj

end HasKPMovingRegularComparison
end Langlands.KazhdanPatterson
