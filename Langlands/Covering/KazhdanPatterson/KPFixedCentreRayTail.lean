import Langlands.Covering.KazhdanPatterson.KPFixedCentreRegularMass

/-! # Removing a test-dependent lower bound on the regular power -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis BaseChange Multiplicative Filter
open scoped Classical

variable {I : Type} {r : ℕ}

/-- Record one complex unit as the first coordinate character of the weight lattice. -/
def kpRayTuple (r : ℕ) (z : ℂˣ) (i : Fin (r + 1)) : ℂˣ := if i = 0 then z else 1

private theorem tuple_eval (z : ℂˣ) (w : StrictWeight (r+1)) (l : ℕ) (hw : 0 < w.val 0) :
    tupleWeightCharacter (kpRayTuple r z) (ofAdd (l • w.val)) = (z : ℂ) ^ (l * (w.val 0).toNat) := by
  change ((∏ i, kpRayTuple r z i ^ ((l • w.val) i) : ℂˣ) : ℂ) = _
  rw [Finset.prod_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simp only [kpRayTuple, ite_true, Pi.smul_apply, nsmul_eq_mul]
    rw [← Int.toNat_of_nonneg hw.le, ← Int.natCast_mul, zpow_natCast, Units.val_pow_eq_pow_val, Int.toNat_natCast]
  · intro j _ hj
    simp [kpRayTuple, hj]

variable (z : Option I → Multiset ℂˣ)

/-- The power sum of the eigenvalues at a fixed level. -/
def kpRayMoment (i : Option I) (k : ℕ) : ℂ := ((z i).map (fun a : ℂˣ => (a : ℂ) ^ k)).sum

private theorem comparison_of_multiples (hr : 0 < r) (a : Option I → ℂ) (l : ℕ)
    (h : ∀ k : ℕ, 0 < k → HasSum (fun i => a (some i) * kpRayMoment z (some i) (l*k))
      (a none * kpRayMoment z none (l*k))) :
    HasKPRegularWeightComparison (fun _ => l) (fun i => (z i).map (kpRayTuple r)) a := by
  intro w hw
  have hw0 : 0 < w.val 0 := by
    rw [← hw]
    exact w.property (show 0 < Fin.last r from hr)
  simpa only [kpRayMoment, Multiset.map_map, Function.comp_def, fun x => tuple_eval x w l hw0]
    using h (w.val 0).toNat (by omega)

private theorem tail_interpolation (P : (ℂˣ → ℂ) → Prop) (h0 : P (fun _ => 0))
    (hlin : ∀ f g h : ℂˣ → ℂ, P f → P g → P h → ∀ u : ℂ, P (fun z => f z + (g z - h z) * u))
    (k N : ℕ) (hp : ∀ j : ℕ, P (fun x => (x : ℂ) ^ (k + (j+1)*N))) (s : Finset ℂˣ) :
    ∃ f : ℂˣ → ℂ, (∀ j : ℕ, P (fun x => (x : ℂ) ^ (j*N) * f x)) ∧
      ∀ x ∈ s, f x = (x : ℂ) ^ k := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun j => by simpa using h0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨f, hf, he⟩ := ih
    refine ⟨fun x => f x + ((x : ℂ) ^ (k + N) - (x : ℂ) ^ N * f x) * ((a : ℂ)^N)⁻¹,
      fun j => ?_, fun x hx => ?_⟩
    · have eq (x : ℂˣ) : (x : ℂ)^(j*N) * (f x + ((x : ℂ) ^ (k + N) - (x : ℂ) ^ N * f x) *
          ((a : ℂ)^N)⁻¹) = (x : ℂ)^(j*N) * f x + ((x : ℂ) ^ (k + (j+1)*N) -
          (x : ℂ)^((j+1)*N) * f x) * ((a : ℂ)^N)⁻¹ := by ring
      simp only [eq]
      exact hlin _ _ _ (hf j) (hp j) (hf (j+1)) _
    · dsimp only
      rcases Finset.mem_insert.mp hx with rfl | hx
      · have hn := x.ne_zero
        rw [pow_add]
        field_simp
        ring
      · rw [he x hx, pow_add]
        ring

/-- Once only finitely many indices contribute, a tail comparison recovers
all moments, including the total multiplicity at power zero. -/
theorem hasSum_kpRayMoment (a : Option I → ℂ)
    (hfin : {i | a i ≠ 0 ∧ z i ≠ 0}.Finite)
    (h : ∀ᶠ j in atTop, HasSum (fun i => a (some i) * kpRayMoment z (some i) j)
      (a none * kpRayMoment z none j)) (k : ℕ) :
    HasSum (fun i => a (some i) * kpRayMoment z (some i) k) (a none * kpRayMoment z none k) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  let E := hfin.toFinset.biUnion fun i => (z i).toFinset
  let P := fun f : ℂˣ → ℂ => HasSum (fun i => a (some i) * ((z (some i)).map f).sum)
    (a none * ((z none).map f).sum)
  have h0 : P (fun _ => 0) := by simp [P]
  have hlin (f g h : ℂˣ → ℂ) (hf : P f) (hg : P g) (hh : P h) (u : ℂ) :
      P (fun x => f x + (g x - h x) * u) := by
    unfold P at *
    simpa only [Multiset.sum_map_add, Multiset.sum_map_mul_right, Multiset.sum_map_sub,
      mul_add, mul_sub, ← mul_assoc] using hf.add ((hg.sub hh).mul_right u)
  obtain ⟨f, hf, he⟩ := tail_interpolation P h0 hlin k N
    (fun j => hN (k + (j+1)*N) (by rw [Nat.succ_mul]; omega)) E
  have eq (i) : a i * ((z i).map f).sum = a i * kpRayMoment z i k := by
    by_cases hn : a i ≠ 0 ∧ z i ≠ 0
    · have heq : (z i).map f = (z i).map (fun x : ℂˣ => (x : ℂ) ^ k) := by
        apply Multiset.map_congr rfl
        intro x hx
        exact he x (Finset.mem_biUnion.mpr ⟨i, hfin.mem_toFinset.mpr hn, Multiset.mem_toFinset.mpr hx⟩)
      rw [heq, kpRayMoment]
    · simp only [not_and_or, not_ne_iff] at hn
      rcases hn with ha | hs <;> simp [kpRayMoment, *]
  simpa only [P, zero_mul, pow_zero, one_mul, eq] using hf 0

variable {P : Type} [Fintype P] {G : P → Type} [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {U : Option I → P → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]

/-- The extra local traces `tr` give the selected product comparison for
all sufficiently high powers. The lower bound may depend on the free tests. -/
def HasKPRayTailComparison (tr : Option I → ℕ → ℂ) (A : Option I → Prop)
    (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v)) : Prop :=
  ∀ f : ∀ v, SchwartzBruhat (G v),
    let t := fun i => if A i then ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v) else 0
    ∀ᶠ k in atTop, HasSum (fun i => t (some i) * tr (some i) k) (t none * tr none k)

/-- Power sums of uniformly bounded length on a ray turn eventual comparisons into
regular product comparisons for the first coordinate character. -/
theorem HasKPRayTailComparison.regular {tr : Option I → ℕ → ℂ} {A : Option I → Prop}
    {μ : ∀ v, Measure (G v)} [∀ v, (μ v).IsHaarMeasure]
    {π : ∀ i v, Representation ℂ (G v) (U i v)} {hπ : ∀ i v, IsAdmissible (π i v)}
    (h : HasKPRayTailComparison tr A μ π hπ) (hr : 0 < r)
    (ht : ∀ i k, 0 < k → tr i k = kpRayMoment z i k)
    {d : ℕ} (hd : 0 < d) (hz : ∀ i, (z i).card ≤ d) :
    HasKPRegularProductComparison (fun _ => 1) (fun i => (z i).map (kpRayTuple r)) A μ π hπ := by
  intro f
  let t (g : ∀ v, SchwartzBruhat (G v)) (i : Option I) :=
    if A i then ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (g v) else 0
  have tail (g : ∀ v, SchwartzBruhat (G v)) :
      ∀ᶠ k in atTop, HasSum (fun i => t g (some i) * kpRayMoment z (some i) k)
        (t g none * kpRayMoment z none k) := by
    filter_upwards [h g, eventually_gt_atTop 0] with k hk hpos
    simpa only [t, fun i => ht i k hpos] using hk
  choose g n he hn using fun v => exists_kpIntegralTraceTest (μ v) (fun i => π i v)
    (fun i => hπ i v) (f v)
  let c (i : Option I) : ℕ := if A i then ∏ v, n v i else 0
  have heq : t g = fun i => (c i : ℂ) := by
    funext i
    simp only [c, t, he, Nat.cast_ite, Nat.cast_zero, Nat.cast_prod]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tail g)
  have hc := comparison_of_multiples z hr (t g) N (fun k hk => hN _ (Nat.le_mul_of_pos_right _ hk))
  rw [heq] at hc
  have hfin : {i | t f i ≠ 0 ∧ z i ≠ 0}.Finite := by
    refine (hc.finite hd (fun i => by simpa only [Multiset.card_map] using hz i)).subset ?_
    rintro i ⟨hi, hzi⟩
    refine ⟨?_, by simpa using hzi⟩
    by_cases ha : A i
    · simp only [c, t, ite_eq_left ha, Finset.prod_ne_zero_iff] at hi ⊢
      exact fun v hv => hn v i (hi v hv)
    · simp [t, ha] at hi
  exact comparison_of_multiples z hr (t f) 1 (fun _ _ => hasSum_kpRayMoment z (t f) hfin (tail f) _)

end Langlands.KazhdanPatterson
