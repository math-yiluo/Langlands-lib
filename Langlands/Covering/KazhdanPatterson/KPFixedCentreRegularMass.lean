import Langlands.Covering.KazhdanPatterson.KPFixedCentreRegularProduct

/-! # Counting all exponents of a regular comparison -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis BaseChange Multiplicative
open scoped Classical

variable {r : ℕ} {I : Type*}

private theorem interpolate_one (P : (ℂ → ℂ) → Prop) (h0 : P (fun _ => 0))
    (hlin : ∀ f g h : ℂ → ℂ, P f → P g → P h → ∀ u : ℂ, P (fun z => f z + (g z - h z) * u))
    (hp : ∀ k : ℕ, P (fun z => z ^ (k+1))) (s : Finset ℂ) (hs : 0 ∉ s) :
    ∃ f : ℂ → ℂ, (∀ k : ℕ, P (fun z => z ^ k * f z)) ∧ ∀ z ∈ s, f z = 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun k => by simpa using h0, by simp⟩
  | @insert a s _ ih =>
    simp only [Finset.mem_insert, not_or] at hs
    obtain ⟨f, hf, he⟩ := ih hs.2
    refine ⟨fun z => f z + (z - z * f z) * a⁻¹, fun k => ?_, fun z hz => ?_⟩
    · have eq (z : ℂ) : z ^ k * (f z + (z - z * f z) * a⁻¹) =
          z ^ k * f z + (z ^ (k+1) - z ^ (k+1) * f z) * a⁻¹ := by ring
      simp only [eq]
      exact hlin _ _ _ (hf k) (hp k) (hf (k+1)) _
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · have hn := Ne.symm hs.1
        field_simp
        ring
      · simp [he z hz]

/-- The sum of multiset sizes with coefficients `a` recovers the source size
with its coefficient. This is the degree zero moment comparison. -/
abbrev HasKPMassComparison {α : Type*} (a : Option I → ℂ) (s : Option I → Multiset α) : Prop :=
    HasSum (fun i => a (some i) * ((s (some i)).card : ℂ)) (a none * ((s none).card : ℂ))

/-- A convergent comparison of all positive powers with finitely many active
terms recovers the zeroth power even though zero is not a regular weight. -/
theorem hasSum_kpMultisetCard (a : Option I → ℂ) (s : Option I → Multiset ℂ)
    (hz : ∀ i, 0 ∉ s i) (hfin : {i | a i ≠ 0 ∧ s i ≠ 0}.Finite)
    (hp : ∀ k : ℕ, 0 < k → HasSum (fun i => a (some i) *
      ((s (some i)).map (fun z => z ^ k)).sum) (a none * ((s none).map (fun z => z ^ k)).sum)) :
    HasKPMassComparison a s := by
  let E := hfin.toFinset.biUnion fun i => (s i).toFinset
  have hE : 0 ∉ E := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    exact hz i (Multiset.mem_toFinset.mp hi)
  let P := fun f : ℂ → ℂ => HasSum (fun i => a (some i) * ((s (some i)).map f).sum)
    (a none * ((s none).map f).sum)
  have h0 : P (fun _ => 0) := by simp [P]
  have hlin (f g h : ℂ → ℂ) (hf : P f) (hg : P g) (hh : P h) (u : ℂ) :
      P (fun z => f z + (g z - h z) * u) := by
    unfold P at *
    simpa only [Multiset.sum_map_add, Multiset.sum_map_mul_right, Multiset.sum_map_sub,
      mul_add, mul_sub, ← mul_assoc] using hf.add ((hg.sub hh).mul_right u)
  obtain ⟨f, hf, he⟩ := interpolate_one P h0 hlin (fun k => hp _ (Nat.succ_pos k)) E hE
  have eq (i) : a i * ((s i).map f).sum = a i * ((s i).card : ℂ) := by
    by_cases hn : a i ≠ 0 ∧ s i ≠ 0
    · have heq : (s i).map f = (s i).map (fun _ => 1) := by
        apply Multiset.map_congr rfl
        intro z hz'
        exact he z (Finset.mem_biUnion.mpr ⟨i, hfin.mem_toFinset.mpr hn, Multiset.mem_toFinset.mpr hz'⟩)
      simp [heq]
    · simp only [not_and_or, not_ne_iff] at hn
      rcases hn with ha | hs <;> simp [*]
  simpa only [P, pow_zero, one_mul, eq] using hf 0

namespace HasKPRegularWeightComparison

/-- Count the full Jacquet multiset by interpolation on one strict ray.
Neither Weyl support nor agreement on the centre is required. -/
theorem mass {l : Option I → ℕ} {m : Option I → Multiset (Fin (r + 1) → ℂˣ)}
    {a : Option I → ℂ} (h : HasKPRegularWeightComparison l m a)
    (hfin : {i | a i ≠ 0 ∧ m i ≠ 0}.Finite) :
    HasKPMassComparison a m := by
  let d : Fin (r + 1) → ℤ := fun i => (r : ℤ) - i.val
  have hd : StrictAnti d := fun _ _ hij => sub_lt_sub_left (Int.ofNat_lt.mpr hij) _
  let s := fun i => (m i).map (fun x => tupleWeightCharacter x (ofAdd (l i • d)))
  have hz (i) : 0 ∉ s i := by
    intro hzero
    obtain ⟨z, _, hval⟩ := Multiset.mem_map.mp hzero
    let χ := tupleWeightCharacter z
    let g := ofAdd (l i • d)
    have he : χ g = 0 := hval
    have := χ.map_mul g g⁻¹
    simp [he] at this
  have hf : {i | a i ≠ 0 ∧ s i ≠ 0}.Finite := by simpa [s] using hfin
  suffices hh : ∀ k : ℕ, 0 < k → HasSum (fun i => a (some i) *
      ((s (some i)).map (fun z => z ^ k)).sum) (a none * ((s none).map (fun z => z ^ k)).sum) by
    simpa only [HasKPMassComparison, s, Multiset.card_map] using hasSum_kpMultisetCard a s hz hf hh
  intro k hk
  let w : StrictWeight (r + 1) := ⟨k • d, fun i j hij => by
    simp only [Pi.smul_apply, nsmul_eq_mul]
    exact mul_lt_mul_of_pos_left (hd hij) (by exact_mod_cast hk)⟩
  have hw : w.val (Fin.last r) = 0 := by simp [w, d]
  have eq (i) : ((m i).map (fun z => tupleWeightCharacter z (ofAdd (l i • w.val)))).sum =
      ((s i).map (fun z => z ^ k)).sum := by
    rw [show l i • w.val = k • (l i • d) from smul_comm _ _ _, ofAdd_nsmul]
    simp only [s, Multiset.map_map, Function.comp_def, map_pow]
  simpa only [eq] using h w hw

end HasKPRegularWeightComparison

section Product

variable {P : Type} {I : Type} [Fintype P] {G : P → Type} [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {U : Option I → P → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
namespace HasKPRegularProductComparison

variable {l : Option I → ℕ} {m : Option I → Multiset (Fin (r + 1) → ℂˣ)}
  {A : Option I → Prop} {μ : ∀ v, Measure (G v)} [∀ v, (μ v).IsHaarMeasure]
  {π : ∀ i v, Representation ℂ (G v) (U i v)} {hπ : ∀ i v, IsAdmissible (π i v)}

/-- The extra place can be replaced by its Jacquet dimension in every
product identity, provided the dimensions are uniformly bounded. -/
theorem mass (h : HasKPRegularProductComparison l m A μ π hπ)
    {n : ℕ} (hn : 0 < n) (hm : ∀ i, (m i).card ≤ n)
    (f : ∀ v, SchwartzBruhat (G v)) :
    let t := fun i => if A i then ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v) else 0
    HasKPMassComparison t m := by
  obtain ⟨c, hc, hdom⟩ := h.integral f
  exact (h f).mass ((hc.finite hn hm).subset fun i hi => ⟨hdom i hi.1, hi.2⟩)

end HasKPRegularProductComparison
end Product
end Langlands.KazhdanPatterson
