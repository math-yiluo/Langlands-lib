import Langlands.Geometry.FormalGroup.DieudonneCovectorCotangent
import Mathlib.Order.Filter.Cofinite

noncomputable section
open Filter
namespace Langlands.WittCovector.Full

universe u
variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p] {ι : Type*}

/-- Uniform nilpotence on a common tail and finite support at each position. -/
structure Sparse (x : ι → Full p R) : Prop where
  bound : ∃ B : TailBound R, ∀ i, B.Contains (x i).coeff
  finite (j : ℕ) : ∀ᶠ i in cofinite, (x i).coeff j = 0

/-- The finite partial sums stabilize at every position. -/
def SumsTo (x : ι → Full p R) (y : Full p R) : Prop :=
  ∀ j, ∀ᶠ s : Finset ι in atTop, (∑ i ∈ s, x i).coeff j = y.coeff j

variable {x y : ι → Full p R} {u v : Full p R}

theorem SumsTo.unique (h : SumsTo x u) (g : SumsTo x v) : u = v := by
  ext j
  obtain ⟨_, a, b⟩ := ((h j).and (g j)).exists
  exact a.symm.trans b

theorem sum_contains {B : TailBound R} (h : ∀ i, B.Contains (x i).coeff) (s : Finset ι) :
    B.Contains (∑ i ∈ s, x i).coeff := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact fun _ _ => B.ideal.zero_mem
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact add_contains (h i) ih

theorem SumsTo.contains (h : SumsTo x u) {B : TailBound R}
    (hb : ∀ i, B.Contains (x i).coeff) : B.Contains u.coeff := by
  intro j hj
  obtain ⟨s, hs⟩ := (h j).exists
  rw [← hs]
  exact sum_contains hb s j hj

private theorem coeff_add_stable {B : TailBound R} (hu : B.Contains u.coeff)
    (hv : B.Contains v.coeff) (j : ℕ) :
    (u + v).coeff j = addWindow p u.coeff v.coeff (max B.start j + B.exponent) j := by
  obtain ⟨n, he, hn⟩ := ((eventually_addWindow u v j).and
    (eventually_ge_atTop (max B.start j + B.exponent))).exists
  exact he.symm.trans (addWindow_stable B.nilpotent hn hu hv)

omit [Fact p.Prime] [CharP R p] in
private theorem window_congr {n : ℕ} (h : ∀ i ∈ Finset.range (n + 1), u.coeff i = v.coeff i) :
    window p n u.coeff = window p n v.coeff := by
  ext i
  rw [window_coeff, window_coeff, h _ (Finset.mem_range.mpr (by omega))]

private theorem eventually_add_coeff {α : Type*} {l : Filter α} {a b : α → Full p R}
    {B : TailBound R} (ha : ∀ i, B.Contains (a i).coeff) (hb : ∀ i, B.Contains (b i).coeff)
    (hu : B.Contains u.coeff) (hv : B.Contains v.coeff)
    (h : ∀ j, ∀ᶠ i in l, (a i).coeff j = u.coeff j)
    (g : ∀ j, ∀ᶠ i in l, (b i).coeff j = v.coeff j) (j : ℕ) :
    ∀ᶠ i in l, (a i + b i).coeff j = (u + v).coeff j := by
  let s := Finset.range (max B.start j + B.exponent + 1)
  filter_upwards [(eventually_all_finset s).mpr (fun i _ => h i),
    (eventually_all_finset s).mpr (fun i _ => g i)] with i hi gi
  rw [coeff_add_stable (ha i) (hb i), coeff_add_stable hu hv, addWindow, addWindow,
    window_congr hi, window_congr gi]

theorem Sparse.add (h : Sparse x) (g : Sparse y) : Sparse (fun i => x i + y i) := by
  obtain ⟨B,hb⟩ := h.bound
  obtain ⟨C,hc⟩ := g.bound
  have ha := fun i => B.merge_contains_left (C := C) (hb i)
  have hd := fun i => B.merge_contains_right (hc i)
  have hz : (B.merge C).Contains (0 : Full p R).coeff := fun _ _ => Ideal.zero_mem _
  refine ⟨⟨B.merge C, fun i => add_contains (ha i) (hd i)⟩, fun j => ?_⟩
  simpa only [zero_add, coeff_zero] using eventually_add_coeff ha hd hz hz h.finite g.finite j

theorem SumsTo.add (h : SumsTo x u) (g : SumsTo y v) (hx : Sparse x) (hy : Sparse y) :
    SumsTo (fun i => x i + y i) (u + v) := by
  obtain ⟨B,hb⟩ := hx.bound
  obtain ⟨C,hc⟩ := hy.bound
  have ha := fun i => B.merge_contains_left (C := C) (hb i)
  have hd := fun i => B.merge_contains_right (hc i)
  intro j
  simp only [Finset.sum_add_distrib]
  exact eventually_add_coeff (sum_contains ha) (sum_contains hd) (h.contains ha) (g.contains hd) h g j

private theorem stable_partial {B : TailBound R} (hb : ∀ i, B.Contains (x i).coeff)
    (hx : Sparse x) (j : ℕ) : ∃ a, ∀ᶠ s : Finset ι in atTop, (∑ i ∈ s, x i).coeff j = a := by
  classical
  have hf : ∀ᶠ i in cofinite, ∀ t ∈ Finset.range (max B.start j + B.exponent + 1),
      (x i).coeff t = (0 : Full p R).coeff t :=
    (eventually_all_finset _).mpr fun t _ => hx.finite t
  let s := (eventually_cofinite.mp hf).toFinset
  refine ⟨(∑ i ∈ s, x i).coeff j, eventually_atTop.mpr ⟨s, ?_⟩⟩
  intro t ht
  rw [← Finset.sdiff_union_of_subset ht]
  have hd : Disjoint (t \ s) s := Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2
  generalize t \ s = w at hd ⊢
  induction w using Finset.induction_on with
  | empty => rw [Finset.empty_union]
  | @insert i w hiw ih =>
    rw [Finset.disjoint_insert_left] at hd
    have hit : i ∉ w ∪ s := by simp [hiw, hd.1]
    have hi : ∀ a ∈ Finset.range (max B.start j + B.exponent + 1),
        (x i).coeff a = (0 : Full p R).coeff a := by
      by_contra hn
      exact hd.1 ((Set.Finite.mem_toFinset _).mpr hn)
    have hz : B.Contains (0 : Full p R).coeff := fun _ _ => B.ideal.zero_mem
    rw [Finset.insert_union, Finset.sum_insert hit, coeff_add_stable (hb i) (sum_contains hb (w ∪ s))]
    unfold addWindow
    rw [window_congr hi]
    exact (coeff_add_stable hz (sum_contains hb (w ∪ s)) j).symm.trans (by rw [zero_add]; exact ih hd.2)

theorem Sparse.sumsTo (h : Sparse x) : ∃ u, SumsTo x u := by
  obtain ⟨B,hb⟩ := h.bound
  choose a ha using stable_partial hb h
  refine ⟨⟨a, B, ?_⟩, ha⟩
  intro j hj
  obtain ⟨s,hs⟩ := (ha j).exists
  rw [← hs]
  exact sum_contains hb s j hj

theorem Sparse.neg (h : Sparse x) : Sparse (fun i => -x i) := by
  obtain ⟨B,hb⟩ := h.bound
  refine ⟨⟨B, fun i => neg_contains (hb i)⟩, fun j => ?_⟩
  have aux {a : Full p R} (ha : B.Contains a.coeff) :
      (-a).coeff j = negWindow p a.coeff (max B.start j + B.exponent) j := by
    obtain ⟨n, he, hn⟩ := ((eventually_negWindow a j).and
      (eventually_ge_atTop (max B.start j + B.exponent))).exists
    exact he.symm.trans (negWindow_stable B.nilpotent hn ha)
  have hz : B.Contains (0 : Full p R).coeff := fun _ _ => B.ideal.zero_mem
  have hf : ∀ᶠ i in cofinite, ∀ t ∈ Finset.range (max B.start j + B.exponent + 1),
      (x i).coeff t = (0 : Full p R).coeff t :=
    (eventually_all_finset _).mpr fun t _ => h.finite t
  filter_upwards [hf] with i hi
  rw [aux (hb i), negWindow, window_congr hi]
  exact (aux hz).symm.trans (by simp)

theorem SumsTo.neg (h : SumsTo x u) (hx : Sparse x) : SumsTo (fun i => -x i) (-u) := by
  obtain ⟨z,hz⟩ := hx.neg.sumsTo
  have h0 := h.add hz hx hx.neg
  have eq : u + z = 0 := h0.unique (fun j => by simp)
  rw [neg_eq_of_add_eq_zero_right eq]; exact hz

theorem SumsTo.map {k : Type*} [Field k] [CharP k p] [PerfectRing k p] [Algebra k R]
    {S : Type u} [CommRing S] [CharP S p] [Algebra k S]
    (h : SumsTo x u) (f : R →ₐ[k] S) : SumsTo (fun i => Full.map f (x i)) (Full.map f u) := by
  intro j
  filter_upwards [h j] with s hs
  rw [← map_sum, map_coeff, map_coeff, hs]

theorem Sparse.map {k : Type*} [Field k] [CharP k p] [PerfectRing k p] [Algebra k R]
    {S : Type u} [CommRing S] [CharP S p] [Algebra k S]
    (h : Sparse x) (f : R →ₐ[k] S) : Sparse (fun i => Full.map f (x i)) := by
  obtain ⟨B,hb⟩ := h.bound
  refine ⟨⟨⟨B.ideal.map f.toRingHom, B.start, B.exponent,
    by rw [← Ideal.map_pow, B.nilpotent, Ideal.map_bot]⟩,
    fun i j hj => Ideal.mem_map_of_mem f.toRingHom (hb i j hj)⟩, fun j => ?_⟩
  filter_upwards [h.finite j] with i hi
  simp [hi]

end Langlands.WittCovector.Full
