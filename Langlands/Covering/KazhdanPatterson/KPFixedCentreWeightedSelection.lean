import Langlands.Covering.KazhdanPatterson.KPFixedCentreNormalizedProducts
import Langlands.Covering.KazhdanPatterson.KPFixedCentreRayInsertion

/-! # Selecting local types in a weighted trace product -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory HarmonicAnalysis
open scoped Classical

variable {I Q : Type} {G : Q → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
    [∀ v, IsTopologicalGroup (G v)] [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)]
    [∀ v, TotallyDisconnectedSpace (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {U : I → Q → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    {E : Q → Type} [∀ v, AddCommGroup (E v)] [∀ v, Module ℂ (E v)]
    (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    (ρ : ∀ v, Representation ℂ (G v) (E v)) (hρ : ∀ v, IsAdmissible (ρ v))
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v))
    (R : ∀ v, Set (G v)) (A : I → Prop) (Y : Finset Q)

/-- At each place, detect the target and exclude any given finite list of
other types. Indices equivalent to a listed one are covered as well. -/
def HasKPTypeTests : Prop :=
  ∀ v (L : Finset I), ∃ g : SchwartzBruhat (G v), Function.support g ⊆ R v ∧
    Character.distribution (μ v) (ρ v) (hρ v) g ≠ 0 ∧
    ∀ i, (∃ j ∈ L, Nonempty ((π i v).Equiv (π j v))) →
      Character.distribution (μ v) (π i v) (hπ i v) g ≠ 0 → Nonempty ((π i v).Equiv (ρ v))

/-- Given tests off a nonempty set `s` of places still to be prescribed,
there is a place `v` of `s` with only finitely many wrong types among the
indices matching on the rest of `s` and detected off `s`. -/
def HasKPFiniteTypeSlices : Prop :=
  ∀ (s : Finset Y), s.Nonempty → ∀ f : ∀ w : Y, SchwartzBruhat (G w.val),
    (∀ w ∉ s, Function.support (f w) ⊆ R w.val ∧
      Character.distribution (μ w.val) (ρ w.val) (hρ w.val) (f w) ≠ 0) →
    ∃ v ∈ s, ∃ L : Finset I, ∀ i, A i →
      (∀ w ∈ s, w ≠ v → Nonempty ((π i w.val).Equiv (ρ w.val))) →
      (∀ w ∉ s, Character.distribution (μ w.val) (π i w.val) (hπ i w.val) (f w) ≠ 0) →
      ¬ Nonempty ((π i v.val).Equiv (ρ v.val)) →
      ∃ j ∈ L, Nonempty ((π i v.val).Equiv (π j v.val))

variable {μ ρ hρ π hπ R A Y}

/-- Without a finiteness assumption, simultaneously avoid arbitrary finite
lists of incorrect local types at each place. -/
theorem HasKPTypeTests.avoid (ht : HasKPTypeTests μ ρ hρ π hπ R)
    (hit : ∀ f : ∀ v : Y, SchwartzBruhat (G v.val),
      (∀ v, Function.support (f v) ⊆ R v.val ∧
        Character.distribution (μ v.val) (ρ v.val) (hρ v.val) (f v) ≠ 0) →
      ∃ i, A i ∧ ∀ v, Character.distribution (μ v.val) (π i v.val) (hπ i v.val) (f v) ≠ 0)
    (L : ∀ _ : Y, Finset I) :
    ∃ i, A i ∧ ∀ v : Y, (∃ j ∈ L v, Nonempty ((π i v.val).Equiv (π j v.val))) →
      Nonempty ((π i v.val).Equiv (ρ v.val)) := by
  choose f hf hn sel using fun v : Y => ht v.val (L v)
  obtain ⟨i, hi, hd⟩ := hit f fun v => ⟨hf v, hn v⟩
  exact ⟨i, hi, fun v h => sel v i h (hd v)⟩

/-- One contributing index can be made to match at all places. Only
nonvanishing detection of a contributing index for each tuple is used. -/
theorem HasKPTypeTests.select (ht : HasKPTypeTests μ ρ hρ π hπ R)
    (hs : HasKPFiniteTypeSlices μ ρ hρ π hπ R A Y)
    (hit : ∀ f : ∀ v : Y, SchwartzBruhat (G v.val),
      (∀ v, Function.support (f v) ⊆ R v.val ∧
        Character.distribution (μ v.val) (ρ v.val) (hρ v.val) (f v) ≠ 0) →
      ∃ i, A i ∧ ∀ v, Character.distribution (μ v.val) (π i v.val) (hπ i v.val) (f v) ≠ 0) :
    ∃ i, A i ∧ ∀ v : Y, Nonempty ((π i v.val).Equiv (ρ v.val)) := by
  let d (i : I) (v : Y) := Character.distribution (μ v.val) (π i v.val) (hπ i v.val)
  let good (v : Y) (g : SchwartzBruhat (G v.val)) := Function.support g ⊆ R v.val ∧
    Character.distribution (μ v.val) (ρ v.val) (hρ v.val) g ≠ 0
  have aux (s : Finset Y) (f : ∀ v : Y, SchwartzBruhat (G v.val))
      (hf : ∀ v ∉ s, good v (f v)) :
      ∃ i, A i ∧ (∀ v ∈ s, Nonempty ((π i v.val).Equiv (ρ v.val))) ∧
        ∀ v ∉ s, d i v (f v) ≠ 0 := by
    induction s using Finset.strongInductionOn generalizing f with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with rfl | hne
      · obtain ⟨i, hi, h⟩ := hit f fun v => hf v (Finset.notMem_empty _)
        exact ⟨i, hi, by simp, fun v _ => h v⟩
      obtain ⟨v, hv, L, hL⟩ := hs s hne f hf
      obtain ⟨g, hg, hn, sel⟩ := ht v.val L
      let u := Function.update f v g
      have hu (w : Y) (hw : w ≠ v) : u w = f w := Function.update_of_ne hw _ _
      have huv : u v = g := Function.update_self _ _ _
      have hu' (w : Y) (hw : w ∉ s.erase v) : good w (u w) := by
        by_cases he : w = v
        · subst w
          rw [huv]
          exact ⟨hg, hn⟩
        rw [hu w he]
        exact hf w fun hw' => hw (Finset.mem_erase.mpr ⟨he, hw'⟩)
      obtain ⟨i, hi, he, hd⟩ := ih _ (Finset.erase_ssubset hv) u hu'
      have old (w : Y) (hw : w ∉ s) : d i w (f w) ≠ 0 := by
        rw [← hu w (fun h => hw (h.symm ▸ hv))]
        exact hd w fun h => hw (Finset.mem_of_mem_erase h)
      have eqv (w : Y) (hw : w ∈ s) (hne : w ≠ v) := he w (Finset.mem_erase.mpr ⟨hne, hw⟩)
      refine ⟨i, hi, ?_, old⟩
      intro w hw
      by_cases h : w = v
      · subst w
        by_contra hbad
        have hh := hd v (Finset.notMem_erase _ _)
        rw [huv] at hh
        exact hbad (sel i (hL i hi eqv old hbad) hh)
      exact eqv w hw h
  obtain ⟨i, hi, h, _⟩ := aux Finset.univ (fun _ => 0) (by simp)
  exact ⟨i, hi, fun v => h v (Finset.mem_univ _)⟩

variable [DecidableEq Q] {b : Q} {g : SchwartzBruhat (G b)} {d : I → ℂ}

/-- Freeze a detecting factor at `b` and retain both its nonvanishing and
the nonvanishing of the coefficient on one common index. -/
theorem HasKPWeightedTraceProduct.detect_insert (hb : b ∉ Y)
    (hg : Character.distribution (μ b) (ρ b) (hρ b) g ≠ 0)
    (f : ∀ v : Y, SchwartzBruhat (G v.val))
    (h : HasKPWeightedTraceProduct μ ρ hρ π hπ A d (kpInsertTest f g))
    (hf : ∀ v, Character.distribution (μ v.val) (ρ v.val) (hρ v.val) (f v) ≠ 0) :
    ∃ i, (A i ∧ d i ≠ 0 ∧ Character.distribution (μ b) (π i b) (hπ i b) g ≠ 0) ∧
      ∀ v, Character.distribution (μ v.val) (π i v.val) (hπ i v.val) (f v) ≠ 0 := by
  have hh (v : ↥(insert b Y)) : Character.distribution (μ v.val) (ρ v.val) (hρ v.val)
      (kpInsertTest f g v) ≠ 0 := by
    rcases v with ⟨v, hv⟩
    rcases Finset.mem_insert.mp hv with rfl | hy
    · rw [kpInsertTest.at_new]
      exact hg
    rw [kpInsertTest.at_old hb f g ⟨v, hy⟩]
    exact hf ⟨v, hy⟩
  obtain ⟨i, hi, hd, htr⟩ := h.exists_nonzero hh
  refine ⟨i, ⟨hi, hd, ?_⟩, ?_⟩
  · rw [← kpInsertTest.at_new f g]
    exact htr ⟨b, Finset.mem_insert_self _ _⟩
  intro v
  rw [← kpInsertTest.at_old hb f g v]
  exact htr ⟨v.val, Finset.mem_insert_of_mem v.property⟩

end Langlands.KazhdanPatterson
