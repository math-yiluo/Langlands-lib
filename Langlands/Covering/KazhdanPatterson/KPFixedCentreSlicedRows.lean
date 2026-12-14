import Langlands.Covering.KazhdanPatterson.KPFixedCentreFiniteSlices

/-! # Selecting auxiliary types on finite slices -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis Filter
open scoped Classical

variable {I P : Type} [Fintype P] {G : P → Type} [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {U : Option I → P → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v))
    (tr : Option I → ℕ → ℂ) (A : Option I → Prop)


/-- A local trace prescription attainable on every finite list of types
and with nonvanishing detected by a single test of unrestricted support. -/
def HasKPSlicedPrescription {J G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {V : J → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] (m : Measure G) [m.IsHaarMeasure]
    (ρ : ∀ i, Representation ℂ G (V i)) (hρ : ∀ i, IsAdmissible (ρ i))
    (R : Set G) (b : J → ℂ) : Prop :=
  (∃ f : SchwartzBruhat G, ∀ i, b i ≠ 0 → Character.distribution m (ρ i) (hρ i) f ≠ 0) ∧
  ∀ s : Finset J, ∃ f : SchwartzBruhat G, Function.support f ⊆ R ∧
    ∀ i, (∃ j ∈ s, Nonempty ((ρ i).Equiv (ρ j))) → Character.distribution m (ρ i) (hρ i) f = b i

variable {μ π hπ tr A}

/-- Select local prescriptions in any order. When applying the finite slice
hypothesis, tests detecting the remaining prescriptions suffice. -/
theorem HasKPRestrictedRayComparison.prescribe {R : ∀ v, Set (G v)}
    (h : HasKPRestrictedRayComparison μ π hπ tr A R) (hs : HasKPFiniteSlices μ π hπ tr A)
    (b : P → Option I → ℂ)
    (hb : ∀ v, HasKPSlicedPrescription (μ v) (fun i => π i v) (fun i => hπ i v) (R v) (b v)) :
    let t := fun i => if A i then ∏ v, b v i else 0
    ∀ᶠ k in atTop, HasSum (fun i => t (some i) * tr (some i) k) (t none * tr none k) := by
  let d := fun v (g : SchwartzBruhat (G v)) i => Character.distribution (μ v) (π i v) (hπ i v) g
  let t (c : P → Option I → ℂ) i := if A i then ∏ v, c v i else 0
  have ext (s : Finset P) (c : P → Option I → ℂ) (hc : ∀ v ∈ s, c v = b v)
      (hf : ∀ v ∉ s, ∃ f : SchwartzBruhat (G v), Function.support f ⊆ R v ∧ d v f = c v) :
      ∀ᶠ k in atTop, HasSum (fun i => t c (some i) * tr (some i) k) (t c none * tr none k) := by
    induction s using Finset.induction_on generalizing c with
    | empty =>
      choose f hr he using fun v => hf v (Finset.notMem_empty _)
      rw [← funext he]
      exact h f hr
    | @insert v s hv ih =>
      have detect (w : P) : ∃ f, ∀ i, c w i ≠ 0 → d w f i ≠ 0 := by
        by_cases hw : w ∈ insert v s
        · rw [hc w hw]; exact (hb w).1
        obtain ⟨f, _, he⟩ := hf w hw
        exact ⟨f, by rw [he]; exact fun _ => id⟩
      choose f hdet using detect
      obtain ⟨S, hS⟩ := hs v f
      obtain ⟨g, hg, heg⟩ := (hb v).2 S
      let u := Function.update c v (d v g)
      have hu (w : P) (hw : w ≠ v) : u w = c w := Function.update_of_ne hw _ _
      have huv : u v = d v g := Function.update_self _ _ _
      have hs' (w : P) (hw : w ∈ s) : u w = b w := by
        rw [hu w (by rintro rfl; contradiction), hc w (Finset.mem_insert_of_mem hw)]
      have hf' (w : P) (hw : w ∉ s) : ∃ f : SchwartzBruhat (G w), Function.support f ⊆ R w ∧ d w f = u w := by
        by_cases he : w = v
        · subst w; exact ⟨g, hg, huv.symm⟩
        rw [hu w he]
        exact hf w (by simp [he, hw])
      filter_upwards [ih u hs' hf', hS] with k hk hSk
      have heq (i : Option I) : t c i * tr i k = t u i * tr i k := by
        by_cases ha : A i
        · by_cases hk' : tr i k = 0
          · simp [hk']
          simp only [t, ite_eq_left ha]
          by_cases hne : ∀ w, w ≠ v → c w i ≠ 0
          · have hj := hSk i ha hk' fun w hw => hdet w i (hne w hw)
            congr 1
            apply Finset.prod_congr rfl
            intro w _
            by_cases he : w = v
            · subst w
              rw [huv, hc v (Finset.mem_insert_self _ _)]
              exact (heg i hj).symm
            rw [hu w he]
          · push Not at hne
            obtain ⟨w, hw, hw0⟩ := hne
            have hw0' : u w i = 0 := by rwa [hu w hw]
            rw [Finset.prod_eq_zero (Finset.mem_univ w) hw0,
              Finset.prod_eq_zero (Finset.mem_univ w) hw0']
        · simp [t, ha]
      rw [heq none]
      exact hk.congr_fun fun i => heq (some i)
  exact ext Finset.univ b (fun _ _ => rfl) (by simp)

section Local

variable {J E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    [LocallyCompactSpace E] [TotallyDisconnectedSpace E] [MeasurableSpace E] [BorelSpace E]
    {V : J → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] (m : Measure E)
    [m.IsHaarMeasure] (ρ : ∀ i, Representation ℂ E (V i)) (hρ : ∀ i, IsAdmissible (ρ i))
    {R : Set E}

/-- Free traces require interpolation only at the given indices. -/
theorem HasKPSlicedPrescription.free (f : SchwartzBruhat E)
    (h : ∀ s : Finset J, ∃ g : SchwartzBruhat E, Function.support g ⊆ R ∧
      ∀ i ∈ s, Character.distribution m (ρ i) (hρ i) g = Character.distribution m (ρ i) (hρ i) f) :
    HasKPSlicedPrescription m ρ hρ R (fun i => Character.distribution m (ρ i) (hρ i) f) := by
  refine ⟨⟨f, fun _ => id⟩, ?_⟩
  intro s
  obtain ⟨g, hg, he⟩ := h s
  refine ⟨g, hg, ?_⟩
  rintro i ⟨j, hj, ⟨e⟩⟩
  dsimp only
  rw [Character.distribution_eq_of_equivariant m (ρ i) (hρ i) (ρ j) (hρ j)
    e.toLinearEquiv (fun x z => LinearMap.congr_fun (e.isIntertwining' x) z)]
  exact he j hj

/-- An indicator on the single target type already detects the support
of the desired auxiliary prescription. -/
theorem HasKPSlicedPrescription.indicator (t : J)
    (h : ∀ A : Set J, (∃ s : Finset J, ∀ i ∈ A, ∃ j ∈ s, Nonempty ((ρ i).Equiv (ρ j))) →
      ∃ g : SchwartzBruhat E, Function.support g ⊆ R ∧
        ∀ i ∈ A, Character.distribution m (ρ i) (hρ i) g = if Nonempty ((ρ i).Equiv (ρ t)) then 1 else 0) :
    HasKPSlicedPrescription m ρ hρ R (fun i => if Nonempty ((ρ i).Equiv (ρ t)) then 1 else 0) := by
  have aux (s : Finset J) := h {i | ∃ j ∈ s, Nonempty ((ρ i).Equiv (ρ j))} ⟨s, fun _ => id⟩
  refine ⟨?_, aux⟩
  obtain ⟨g, _, hg⟩ := aux {t}
  refine ⟨g, fun i hi => ?_⟩
  have he : Nonempty ((ρ i).Equiv (ρ t)) := by by_contra hn; simp [hn] at hi
  rwa [hg i ⟨t, Finset.mem_singleton_self _, he⟩]

end Local

/-- Use one comparison on the union of free and auxiliary places. The
selected row keeps exactly the indices with the chosen auxiliary types. -/
theorem HasKPRestrictedRayComparison.rows {Q : Type} [DecidableEq Q]
    {H : Q → Type} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)] [∀ v, IsTopologicalGroup (H v)]
    [∀ v, T2Space (H v)] [∀ v, LocallyCompactSpace (H v)] [∀ v, TotallyDisconnectedSpace (H v)]
    [∀ v, MeasurableSpace (H v)] [∀ v, BorelSpace (H v)]
    {W : Option I → Q → Type} [∀ i v, AddCommGroup (W i v)] [∀ i v, Module ℂ (W i v)]
    (m : ∀ v, Measure (H v)) [∀ v, (m v).IsHaarMeasure]
    (ρ : ∀ i v, Representation ℂ (H v) (W i v)) (ha : ∀ i v, IsAdmissible (ρ i v))
    {R : ∀ v, Set (H v)} {T B : Finset Q} (hd : Disjoint T B)
    (h : HasKPRestrictedRayComparison (fun v : ↥(T ∪ B) => m v.val)
      (fun i (v : ↥(T ∪ B)) => ρ i v.val) (fun i v => ha i v.val) tr A (fun v => R v.val))
    (hs : HasKPFiniteSlices (fun v : ↥(T ∪ B) => m v.val)
      (fun i (v : ↥(T ∪ B)) => ρ i v.val) (fun i v => ha i v.val) tr A)
    (hf : ∀ v ∈ T, ∀ f : SchwartzBruhat (H v),
      HasKPSlicedPrescription (m v) (fun i => ρ i v) (fun i => ha i v) (R v)
        (fun i => Character.distribution (m v) (ρ i v) (ha i v) f))
    (t : Option I) (hb : ∀ v ∈ B,
      HasKPSlicedPrescription (m v) (fun i => ρ i v) (fun i => ha i v) (R v)
        (fun i => if Nonempty ((ρ i v).Equiv (ρ t v)) then 1 else 0)) :
    HasKPRayTailComparison tr (fun i => A i ∧ ∀ v ∈ B, Nonempty ((ρ i v).Equiv (ρ t v)))
      (fun v : T => m v.val) (fun i (v : T) => ρ i v.val) (fun i v => ha i v.val) := by
  intro f
  let d (v : Q) (i : Option I) := if hv : v ∈ T then
      Character.distribution (m v) (ρ i v) (ha i v) (f ⟨v,hv⟩)
    else if Nonempty ((ρ i v).Equiv (ρ t v)) then (1 : ℂ) else 0
  have hp (v : ↥(T ∪ B)) : HasKPSlicedPrescription (m v.val) (fun i => ρ i v.val)
      (fun i => ha i v.val) (R v.val) (d v.val) := by
    by_cases hv : v.val ∈ T
    · simpa only [d, dite_eq_left hv] using hf v.val hv (f ⟨v.val,hv⟩)
    · simpa only [d, dite_eq_right hv] using hb v.val ((Finset.mem_union.mp v.property).resolve_left hv)
  have he (i : Option I) : (if A i then ∏ v : ↥(T ∪ B), d v.val i else 0) =
      if A i ∧ ∀ v ∈ B, Nonempty ((ρ i v).Equiv (ρ t v)) then
        ∏ v : T, Character.distribution (m v.val) (ρ i v.val) (ha i v.val) (f v) else 0 := by
    have ht : (∏ v ∈ T, d v i) = ∏ v : T,
        Character.distribution (m v.val) (ρ i v.val) (ha i v.val) (f v) := by
      rw [Finset.prod_subtype T (p := fun v => v ∈ T) (fun _ => Iff.rfl)]
      apply Finset.prod_congr rfl
      intro v _
      exact dite_eq_left v.property
    have hn (v) (hv : v ∈ B) : v ∉ T := fun hmem => Finset.disjoint_left.mp hd hmem hv
    rw [← Finset.prod_subtype (T ∪ B) (fun _ => Iff.rfl) (fun v => d v i), Finset.prod_union hd, ht]
    by_cases hi : ∀ v ∈ B, Nonempty ((ρ i v).Equiv (ρ t v))
    · have h1 : (∏ v ∈ B, d v i) = 1 := Finset.prod_eq_one fun v hv => by
        simp [d, hn v hv, hi v hv]
      by_cases ha : A i
      · rw [ite_eq_left ha, ite_eq_left ⟨ha, hi⟩, h1, mul_one]
      · simp [ha]
    · have h0 : (∏ v ∈ B, d v i) = 0 := by
        push Not at hi
        obtain ⟨v, hv, he⟩ := hi
        exact Finset.prod_eq_zero hv (by simp [d, hn v hv, he])
      simp only [h0, mul_zero, ite_self, ite_eq_right (not_and_of_not_right _ hi)]
  have hc := h.prescribe hs (fun v => d v.val) hp
  simpa only [he] using hc

end Langlands.KazhdanPatterson
