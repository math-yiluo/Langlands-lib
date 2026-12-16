import Langlands.Covering.KazhdanPatterson.KPFixedCentreSlicedRows
import Langlands.Covering.KazhdanPatterson.KPFixedCentreWeightedRow

/-! # Removing extra finite places from a ray comparison -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis Filter
open scoped Classical

/-- A finite family of traces can detect one equivalence class, even on
support sets for which only interpolation of unrestricted traces is known. -/
theorem HasKPSlicedPrescription.indicator_of_interpolation {J E : Type} [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [LocallyCompactSpace E]
    [TotallyDisconnectedSpace E] [MeasurableSpace E] [BorelSpace E]
    {V : J → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] (m : Measure E)
    [m.IsHaarMeasure] (ρ : ∀ i, Representation ℂ E (V i)) (hρ : ∀ i, IsAdmissible (ρ i))
    (hi : ∀ i, (ρ i).IsIrreducible) (t : J) {R : Set E}
    (h : ∀ (s : Finset J) (f : SchwartzBruhat E), ∃ g : SchwartzBruhat E,
      Function.support g ⊆ R ∧ ∀ i ∈ s, Character.distribution m (ρ i) (hρ i) g =
        Character.distribution m (ρ i) (hρ i) f) :
    HasKPSlicedPrescription m ρ hρ R (fun i => if Nonempty ((ρ i).Equiv (ρ t)) then 1 else 0) := by
  obtain ⟨u, d, ht, hu, sel⟩ := exists_kpCornerSelector m ρ hρ hi t
  have hd : (d t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht
  have eqv (i j : J) (e : (ρ i).Equiv (ρ j)) :=
    Character.distribution_eq_of_equivariant m (ρ i) (hρ i) (ρ j) (hρ j) e.toLinearEquiv
      (fun x z => LinearMap.congr_fun (e.isIntertwining' x) z)
  apply HasKPSlicedPrescription.indicator
  rintro A ⟨s, hs⟩
  let S := s.filter fun i => d i ≠ 0
  have hS : ∀ i ∈ insert t S, d i ≠ 0 := by
    intro i hi'
    rcases Finset.mem_insert.mp hi' with rfl | hi'
    · exact ht
    · exact (Finset.mem_filter.mp hi').2
  obtain ⟨f, hf, hsel⟩ := sel _ (Finset.mem_insert_self _ _) hS
  obtain ⟨g, hg, htr⟩ := h s ((d t : ℂ)⁻¹ • f)
  refine ⟨g, hg, ?_⟩
  intro i hi'
  obtain ⟨j, hj, ⟨e⟩⟩ := hs i hi'
  have he : Nonempty ((ρ i).Equiv (ρ t)) ↔ Nonempty ((ρ j).Equiv (ρ t)) :=
    ⟨fun ⟨a⟩ => ⟨e.symm.trans a⟩, fun ⟨a⟩ => ⟨e.trans a⟩⟩
  rw [eqv i j e, htr j hj, map_smul, smul_eq_mul, if_congr he rfl rfl]
  by_cases hj0 : d j = 0
  · have hn : ¬ Nonempty ((ρ j).Equiv (ρ t)) := by
      rintro ⟨a⟩
      apply hd
      rw [← hu t, ← eqv j t a, hu j, hj0, Nat.cast_zero]
    rw [hf j hj0, mul_zero, ite_eq_right hn]
  · rw [hsel j (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hj, hj0⟩))]
    split <;> simp [hd]

variable {I Q : Type} {H : Q → Type} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
    [∀ v, IsTopologicalGroup (H v)] [∀ v, T2Space (H v)] [∀ v, LocallyCompactSpace (H v)]
    [∀ v, TotallyDisconnectedSpace (H v)] [∀ v, MeasurableSpace (H v)] [∀ v, BorelSpace (H v)]
    {W : Option I → Q → Type} [∀ i v, AddCommGroup (W i v)] [∀ i v, Module ℂ (W i v)]
    (m : ∀ v, Measure (H v)) [∀ v, (m v).IsHaarMeasure]
    (ρ : ∀ i v, Representation ℂ (H v) (W i v)) (ha : ∀ i v, IsAdmissible (ρ i v))
    (tr : Option I → ℕ → ℂ) (A : Option I → Prop) (R : ∀ v, Set (H v))

/-- The restricted comparison and finiteness of each local slice on `T`.
Both are relative to the same predicate on the contributing terms. -/
def HasKPRaySlice (T : Finset Q) : Prop :=
  HasKPFiniteSlices (fun v : T => m v.val) (fun i (v : T) => ρ i v.val)
    (fun i v => ha i v.val) tr A ∧
  HasKPRestrictedRayComparison (fun v : T => m v.val) (fun i (v : T) => ρ i v.val)
    (fun i v => ha i v.val) tr A (fun v => R v.val)

variable {m ρ ha tr A R}

/-- Remove places in `Y` outside `T` by imposing the type of the distinguished
term at each such place. Finiteness descends using just the detecting tests. -/
theorem HasKPRaySlice.restrict {T Y : Finset Q} (h : HasKPRaySlice m ρ ha tr A R Y)
    (hTY : T ⊆ Y) {A' : Option I → Prop}
    (hA : ∀ i, A' i ↔ A i ∧ ∀ v ∈ Y, v ∉ T → Nonempty ((ρ i v).Equiv (ρ none v)))
    (hb : ∀ v ∈ Y, v ∉ T → HasKPSlicedPrescription (m v) (fun i => ρ i v) (fun i => ha i v)
      (R v) (fun i => if Nonempty ((ρ i v).Equiv (ρ none v)) then 1 else 0)) :
    HasKPRaySlice m ρ ha tr A' R T := by
  constructor
  · intro v f
    let v' : Y := ⟨v.val, hTY v.property⟩
    have detect (w : Y) : ∃ g : SchwartzBruhat (H w.val), ∀ i, A' i → w ≠ v' →
        (∀ z : T, z ≠ v → Character.distribution (m z.val) (ρ i z.val) (ha i z.val) (f z) ≠ 0) →
        Character.distribution (m w.val) (ρ i w.val) (ha i w.val) g ≠ 0 := by
      by_cases hw : w.val ∈ T
      · exact ⟨f ⟨w.val, hw⟩, fun _ _ hn he => he ⟨w.val, hw⟩
          (fun heq => hn (Subtype.ext (congrArg (fun z : T => z.val) heq)))⟩
      obtain ⟨g, hg⟩ := (hb _ w.property hw).1
      exact ⟨g, fun i hi _ _ => hg i (by simp [((hA i).mp hi).2 _ w.property hw])⟩
    choose g hg using detect
    obtain ⟨s, hs⟩ := h.1 v' g
    refine ⟨s, ?_⟩
    filter_upwards [hs] with k hk i hi htr hf
    exact hk i ((hA i).mp hi).1 htr fun w hw => hg w i hi hw hf
  · intro f hf
    let d (v : Q) (i : Option I) := if hv : v ∈ T then
        Character.distribution (m v) (ρ i v) (ha i v) (f ⟨v, hv⟩)
      else if Nonempty ((ρ i v).Equiv (ρ none v)) then (1 : ℂ) else 0
    have hp (v : Y) : HasKPSlicedPrescription (m v.val) (fun i => ρ i v.val)
        (fun i => ha i v.val) (R v.val) (d v.val) := by
      by_cases hv : v.val ∈ T
      · simp only [d, dite_eq_left hv]
        exact HasKPSlicedPrescription.free _ _ _ (f ⟨v.val, hv⟩)
          fun _ => ⟨_, hf ⟨v.val, hv⟩, fun _ _ => rfl⟩
      · simpa only [d, dite_eq_right hv] using hb _ v.property hv
    have he (i : Option I) : (if A i then ∏ v : Y, d v.val i else 0) =
        if A' i then ∏ v : T, Character.distribution (m v.val) (ρ i v.val) (ha i v.val) (f v)
        else 0 := by
      rw [← Finset.prod_subtype Y (fun _ => Iff.rfl) (fun v => d v i)]
      by_cases hi : A' i
      · obtain ⟨hi', heq⟩ := (hA i).mp hi
        rw [ite_eq_left hi', ite_eq_left hi, ← Finset.prod_subset hTY
          (f := fun v => d v i) (fun v hv hn => by simp [d, hn, heq v hv hn]),
          Finset.prod_subtype T (p := fun v => v ∈ T) (fun _ => Iff.rfl)]
        exact Finset.prod_congr rfl fun v _ => dite_eq_left v.property
      · rw [ite_eq_right hi]
        split
        next hi' =>
          have hn := mt (fun h' => (hA i).mpr ⟨hi', h'⟩) hi
          push Not at hn
          obtain ⟨v, hv, ht, heq⟩ := hn
          exact Finset.prod_eq_zero hv (by simp [d, ht, heq])
        next => rfl
    simpa only [he] using h.2.prescribe h.1 (fun v => d v.val) hp

end Langlands.KazhdanPatterson
