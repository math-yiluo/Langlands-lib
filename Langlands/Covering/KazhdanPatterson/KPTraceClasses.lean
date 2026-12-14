import Langlands.Representation.Character.WeightedTest

/-! # Grouping a summable trace comparison by representation classes -/

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis

/-- Group repeated terms once for all tests. Only equivalence classes with a
nonzero total coefficient remain, with a representative of nonzero original
weight. Finitely many classes of nonzero-weight terms suffice for finiteness. -/
def KPTraceClassesStatement : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] {ι : Type} {V : ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ G (V i)) (hρ : ∀ i, IsAdmissible (ρ i)) (m : ι → ℂ),
    ∃ (B : Type) (q : ι → B) (s : Set B) (rep : s → ι) (a : s → ℂ),
      (∀ i j, q i = q j ↔ Nonempty ((ρ i).Equiv (ρ j))) ∧
      (∀ b, q (rep b) = b.val ∧ m (rep b) ≠ 0 ∧ a b ≠ 0 ∧
        HasSum (fun i : q ⁻¹' {b.val} => m i.val) (a b)) ∧
      (∀ b c, Nonempty ((ρ (rep b)).Equiv (ρ (rep c))) → b = c) ∧
      ((∃ t : Finset ι, ∀ i, m i ≠ 0 → ∃ j ∈ t, Nonempty ((ρ i).Equiv (ρ j))) → Finite s) ∧
      ∀ [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure]
        (f : SchwartzBruhat G) (z : ℂ),
        HasSum (fun i => m i * Character.distribution ν (ρ i) (hρ i) f) z →
        HasSum (fun b => a b * Character.distribution ν (ρ (rep b)) (hρ (rep b)) f) z

theorem kpTraceClasses : KPTraceClassesStatement := by
  classical
  intro G _ _ _ _ _ _ ι V _ _ ρ hρ m
  let R : Setoid ι := {
    r := fun i j => Nonempty ((ρ i).Equiv (ρ j))
    iseqv := ⟨fun i => ⟨Representation.Equiv.refl _⟩,
      fun h => h.map (fun e => e.symm),
      fun h h' => h.elim fun e => h'.map (fun e' => e.trans e')⟩ }
  let B := Quotient R
  let q : ι → B := Quotient.mk R
  have hq (i j) : q i = q j ↔ Nonempty ((ρ i).Equiv (ρ j)) :=
    ⟨Quotient.exact, by intro h; apply Quotient.sound; exact h⟩
  let M (b : B) := ∑' i : q ⁻¹' {b}, m i.val
  let s := Function.support M
  have hex (b : s) : ∃ i, q i = b.val ∧ m i ≠ 0 := by
    by_contra h
    apply b.property
    refine (tsum_congr ?_).trans tsum_zero
    intro i
    exact Classical.byContradiction fun hi => h ⟨i.val, i.property, hi⟩
  choose rep hrep hm using hex
  refine ⟨B, q, s, rep, fun b => M b.val, hq, ?_, ?_, ?_, ?_⟩
  · intro b
    refine ⟨hrep b, hm b, b.property, ?_⟩
    have hs : Summable (fun i : q ⁻¹' {b.val} => m i.val) :=
      Classical.byContradiction fun h => b.property (tsum_eq_zero_of_not_summable h)
    exact hs.hasSum
  · intro b c h
    exact Subtype.ext ((hrep b).symm.trans (((hq _ _).mpr h).trans (hrep c)))
  · rintro ⟨t, ht⟩
    have hsub : s ⊆ q '' (t : Set ι) := by
      intro b hb
      obtain ⟨j, hj, he⟩ := ht _ (hm ⟨b, hb⟩)
      exact ⟨j, hj, ((hq _ _).mpr he).symm.trans (hrep ⟨b, hb⟩)⟩
    exact ((t.finite_toSet.image q).subset hsub).to_subtype
  · intro _ _ ν _ f z h
    let T (i : ι) := Character.distribution ν (ρ i) (hρ i) f
    have he (i j) (hij : q i = q j) : T i = T j := by
      obtain ⟨e⟩ := (hq i j).mp hij
      exact DFunLike.congr_fun (Character.distribution_eq_of_equiv ν (hρ i) (hρ j) e) f
    have hgroup : HasSum (fun b => M b * T (Quotient.out b)) z := by
      refine (h.tsum_fiberwise q).congr_fun fun b => ?_
      unfold M
      rw [← tsum_mul_right]
      refine tsum_congr fun i => ?_
      exact congrArg (m i.val * ·) (he _ _ ((Quotient.out_eq b).trans
        (show q i.val = b from i.property).symm))
    have hsub : Function.support (fun b => M b * T (Quotient.out b)) ⊆ s := by
      intro b hb
      exact left_ne_zero_of_mul hb
    refine ((hasSum_subtype_iff_of_support_subset hsub).mpr hgroup).congr_fun fun b => ?_
    exact congrArg (M b.val * ·) (he _ _ ((hrep b).trans (Quotient.out_eq b.val).symm))

end Langlands.KazhdanPatterson
