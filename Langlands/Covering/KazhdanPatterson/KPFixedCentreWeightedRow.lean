import Langlands.Covering.KazhdanPatterson.KPFixedCentreRegularMass
import Langlands.LinearAlgebra.FiniteSimpleTrace

/-! # Multiplicity recovery with integral weights at the free places -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis CharacterSeparation
open scoped Classical

section Corner

variable {I : Type} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {U : I → Type} [∀ i, AddCommGroup (U i)]
    [∀ i, Module ℂ (U i)]

set_option maxHeartbeats 1000000 in
/-- The initial test gives integral dimensions. At the same level one can
then isolate a chosen type within any finite set visible at this level. -/
theorem exists_kpCornerSelector (μ : Measure G) [μ.IsHaarMeasure]
    (π : ∀ i, Representation ℂ G (U i)) (hπ : ∀ i, IsAdmissible (π i))
    (hi : ∀ i, (π i).IsIrreducible) (j : I) :
    ∃ (g : SchwartzBruhat G) (d : I → ℕ), d j ≠ 0 ∧
      (∀ i, Character.distribution μ (π i) (hπ i) g = (d i : ℂ)) ∧
      ∀ s : Finset I, j ∈ s → (∀ i ∈ s, d i ≠ 0) → ∃ f : SchwartzBruhat G,
        (∀ i, d i = 0 → Character.distribution μ (π i) (hπ i) f = 0) ∧
        ∀ i ∈ s, Character.distribution μ (π i) (hπ i) f =
          if Nonempty ((π i).Equiv (π j)) then (d j : ℂ) else 0 := by
  have := nontrivial_of_isIrreducible (hi j)
  obtain ⟨x, hx⟩ := exists_ne (0 : U j)
  obtain ⟨K, hK, hxK, _⟩ := exists_compactOpen_fixed (hπ j).1 (hπ j).1 x x
  let M := fun i => fixedVectors (π i) K.toSubgroup
  have : ∀ i, FiniteDimensional ℂ (M i) := fun i => (hπ i).2 K
  let d := fun i => Module.finrank ℂ (M i)
  refine ⟨Character.cornerTestFunction μ K hK 1, d, ?_, ?_, ?_⟩
  · have : Nontrivial (M j) := ⟨⟨⟨x, hxK⟩, 0, fun he => hx (congrArg Subtype.val he)⟩⟩
    exact Module.finrank_pos.ne'
  · intro i
    rw [Character.distribution_cornerTestFunction, map_one]
    exact LinearMap.trace_one ℂ _
  intro s hj hs
  let A := Hecke.HeckeAlgebra.Corner μ K hK
  let : ∀ i, Module A (M i) := fun i => Hecke.cornerModule μ (π i) (hπ i).1 K hK
  have : ∀ i, IsScalarTower ℂ A (M i) := fun i => Hecke.cornerModule_isScalarTower μ (π i) (hπ i).1 K hK
  have hnt (i : s) : Nontrivial (M i.val) := Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero (hs _ i.property))
  have hsimp (i : s) : IsSimpleModule A (M i.val) :=
    CompactCoefficientClass.isSimpleModule_fixedVectors μ (π i.val) (hπ i.val).1 K hK (hi i.val)
      (Submodule.nontrivial_iff_ne_bot.mp (hnt i))
  let tr := fun (i : I) (r : A) => Character.distribution μ (π i) (hπ i) (Character.cornerTestFunction μ K hK r)
  let R := Set.range (fun i : s => tr i.val)
  let pick (q : R) : s := Classical.choose q.property
  have pick_eq (q : R) : tr (pick q).val = q.val := Classical.choose_spec q.property
  let N := fun q : R => M (pick q).val
  have : ∀ q : R, IsSimpleModule A (N q) := fun q => hsimp (pick q)
  have equiv (i k : s) (φ : M i.val ≃ₗ[A] M k.val) : Nonempty ((π i.val).Equiv (π k.val)) := by
    have := hnt i
    obtain ⟨z, hz⟩ := exists_ne (0 : M i.val)
    have hz' : (z : U i.val) ≠ 0 := fun h => hz (Subtype.ext h)
    have hw : (φ z : U k.val) ≠ 0 := fun h => hz (φ.map_eq_zero_iff.mp (Subtype.ext h))
    refine Hecke.nonempty_equiv_of_cornerAction_eq_zero_iff μ K hK (hπ i.val).1 (hi i.val)
      (hπ k.val).1 (hi k.val) z (φ z) hz' hw fun e => ?_
    change e • z = 0 ↔ e • φ z = 0
    rw [← φ.map_smul, φ.map_eq_zero_iff]
  have same (i k : I) (e : (π i).Equiv (π k)) : tr i = tr k := by
    unfold tr
    rw [Character.distribution_eq_of_equivariant μ (π i) (hπ i) (π k) (hπ k) e.toLinearEquiv
      (fun g x => LinearMap.congr_fun (e.isIntertwining' g) x)]
  have hne : Pairwise (fun i k => ¬ Nonempty (N i ≃ₗ[A] N k)) := by
    rintro i k hik ⟨φ⟩
    obtain ⟨e⟩ := equiv (pick i) (pick k) φ
    exact hik (Subtype.ext ((pick_eq i).symm.trans ((same _ _ e).trans (pick_eq k))))
  let q (i : s) : R := ⟨tr i.val, i, rfl⟩
  let j' : s := ⟨j, hj⟩
  obtain ⟨r, hr⟩ := FiniteSimpleTrace.exists_action_projection (A := A) (fun u => ↥(N u)) hne (q j')
  refine ⟨Character.cornerTestFunction μ K hK r, ?_, ?_⟩
  · intro i hd
    exact Character.distribution_cornerTestFunction_of_finrank_eq_zero μ (π i) (hπ i) K hK hd r
  have hr' (i : s) : tr i.val r = if q i = q j' then (d (pick (q i)).val : ℂ) else 0 := by
    change (q i).val r = _
    rw [← pick_eq (q i)]
    unfold tr
    rw [Character.distribution_cornerTestFunction]
    change LinearMap.trace ℂ (N (q i)) (DistribSMul.toLinearMap ℂ (N (q i)) r) = _
    rw [hr]
    split <;> simp [N, d]
  have hdim (i : s) : d (pick (q i)).val = d i.val := by
    have h := congrFun (pick_eq (q i)) (1 : A)
    change tr (pick (q i)).val 1 = tr i.val 1 at h
    simp only [tr, Character.distribution_cornerTestFunction, map_one, LinearMap.trace_one] at h
    exact Nat.cast_injective (R := ℂ) h
  intro i his
  let i' : s := ⟨i, his⟩
  change tr i r = _
  split_ifs with he
  · rw [same _ _ he.some, hr' j', ite_eq_left rfl, hdim]
  · refine (hr' i').trans (ite_eq_right ?_)
    intro heq
    apply he
    have : IsSimpleModule A (M i) := hsimp i'
    have : IsSimpleModule A (M j) := hsimp j'
    apply equiv i' j'
    exact Classical.choice (CharacterSeparation.nonempty_linearEquiv_of_trace_eq (A := A)
      (M := M i) (N := M j) (fun u => by
        have he' : tr i u = tr j u := congrFun (congrArg Subtype.val heq) u
        simp only [tr, Character.distribution_cornerTestFunction] at he'
        exact he'))

end Corner

variable {I P : Type} [Fintype P] {G : P → Type} [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {U : Option I → P → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]

/-- A product trace identity with natural weights, the source at `none`. -/
def HasKPWeightedRow (c : Option I → ℕ) (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v)) : Prop :=
  ∀ f : ∀ v, SchwartzBruhat (G v),
    let t := fun i => (c i : ℂ) * ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v)
    HasSum (fun i => t (some i)) (t none)

variable {c : Option I → ℕ} {μ : ∀ v, Measure (G v)} [∀ v, (μ v).IsHaarMeasure]
  {π : ∀ i v, Representation ℂ (G v) (U i v)} {hπ : ∀ i v, IsAdmissible (π i v)}

/-- Count the Jacquet exponents before comparing the free components. -/
theorem HasKPRegularProductComparison.weightedRow {r : ℕ} {l : Option I → ℕ}
    {m : Option I → Multiset (Fin (r + 1) → ℂˣ)} {A : Option I → Prop}
    (h : HasKPRegularProductComparison l m A μ π hπ) {n : ℕ} (hn : 0 < n)
    (hm : ∀ i, (m i).card ≤ n) :
    HasKPWeightedRow (fun i => if A i then (m i).card else 0) μ π hπ := by
  intro f t
  have he (i) : t i = (if A i then
      ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v) else 0) * ((m i).card : ℂ) := by
    by_cases ha : A i <;> simp [ha, t, mul_comm]
  simp only [he]
  exact h.mass hn hm f

namespace HasKPWeightedRow

set_option maxHeartbeats 900000 in
/-- A type contributing with positive weight must be the source type at
all free places. The total weight is then determined without any tests. -/
theorem recover (h : HasKPWeightedRow c μ π hπ) (hi : ∀ i v, (π i v).IsIrreducible) :
    (∀ i, c (some i) ≠ 0 → ∀ v, Nonempty ((π (some i) v).Equiv (π none v))) ∧
      HasSum (fun i => (c (some i) : ℝ)) (c none : ℝ) := by
  let t (i : Option I) (f : ∀ v, SchwartzBruhat (G v)) :=
    ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v)
  have heq (j : I) (hj : c (some j) ≠ 0) (w : P) : Nonempty ((π (some j) w).Equiv (π none w)) := by
    by_contra hne
    choose g d hd hg hf using fun v => exists_kpCornerSelector (μ v) (fun i => π i v)
      (fun i => hπ i v) (fun i => hi i v) (some j)
    let D (i : Option I) := ∏ v, d v i
    have hjD : D (some j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => hd v
    have hsum : HasSum (fun i => ((c (some i) * D (some i) : ℕ) : ℂ)) ((c none * D none : ℕ) : ℂ) := by
      simpa only [hg, D, Nat.cast_mul, Nat.cast_prod] using h g
    have hfin : {i | c i * D i ≠ 0}.Finite := by
      have hl := hsum.summable.tendsto_cofinite_zero
      have hs := Filter.eventually_cofinite.mp (hl.eventually (Metric.ball_mem_nhds _ one_pos))
      refine ((hs.image some).union (Set.finite_singleton none)).subset ?_
      rintro (_ | i) ha
      · exact Or.inr rfl
      · refine Or.inl ⟨i, ?_, rfl⟩
        intro hb
        simp only [dist_zero_right, Complex.norm_natCast] at hb
        exact ha (Nat.lt_one_iff.mp (by exact_mod_cast hb))
    let s := hfin.toFinset
    have hs (i) : i ∈ s ↔ c i * D i ≠ 0 := hfin.mem_toFinset
    have hj' := (hs _).mpr (mul_ne_zero hj hjD)
    choose f hz hsel using fun v => hf v s hj' (fun i hi' =>
      Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ((hs _).mp hi')).2 v (Finset.mem_univ _))
    let B (i : Option I) := ∀ v, Nonempty ((π i v).Equiv (π (some j) v))
    let a (i) := if i ∈ s ∧ B i then c i * D (some j) else 0
    have ha (i) : (c i : ℂ) * t i f = (a i : ℂ) := by
      by_cases hmem : i ∈ s
      · by_cases hb : B i
        · simp only [t, hsel _ i hmem, ite_eq_left (hb _), a, ite_eq_left (And.intro hmem hb),
            Nat.cast_mul, D, Nat.cast_prod]
        · have hb' : ¬ ∀ v, Nonempty ((π i v).Equiv (π (some j) v)) := hb
          obtain ⟨v, hv⟩ := not_forall.mp hb'
          have ht : t i f = 0 := Finset.prod_eq_zero (Finset.mem_univ v)
            ((hsel v i hmem).trans (ite_eq_right hv))
          simp [ht, a, hb]
      · have hzero : c i * D i = 0 := not_ne_iff.mp (mt (hs i).mpr hmem)
        rcases mul_eq_zero.mp hzero with hci | hdi
        · simp [hci, a, hmem]
        · obtain ⟨v, hv, hzero'⟩ := Finset.prod_eq_zero_iff.mp hdi
          have ht : t i f = 0 := Finset.prod_eq_zero hv (hz v i hzero')
          simp [ht, a, hmem]
    have hb : ¬ B none := fun hb => hne ⟨(hb w).some.symm⟩
    have hs0 : HasSum (fun i => (a (some i) : ℂ)) 0 := by
      have h' : HasSum (fun i => (c (some i) : ℂ) * t (some i) f) ((c none : ℂ) * t none f) := h f
      simp only [ha, show a none = 0 by simp [a, hb], Nat.cast_zero] at h'
      exact h'
    have hr : HasSum (fun i => (a (some i) : ℝ)) 0 := by simpa using Complex.hasSum_re hs0
    have hjpos : a (some j) ≠ 0 := by
      have hb' : B (some j) := fun v => ⟨Representation.Equiv.refl _⟩
      simpa only [a, ite_eq_left (And.intro hj' hb')] using mul_ne_zero hj hjD
    exact (not_lt_of_ge (le_hasSum hr j (fun i _ => Nat.cast_nonneg _)))
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hjpos))
  refine ⟨heq, ?_⟩
  choose f hf using fun v => exists_distribution_ne_zero (μ v) (hπ none v) (hi none v)
  have hn : t none f ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => hf v
  have hsum : HasSum (fun i => (c (some i) : ℂ) * t none f) ((c none : ℂ) * t none f) := by
    refine (h f).congr_fun fun i => ?_
    by_cases hc : c (some i) = 0
    · simp [hc]
    · congr 1
      refine Finset.prod_congr rfl fun v _ => ?_
      obtain ⟨e⟩ := heq i hc v
      rw [Character.distribution_eq_of_equivariant (μ v) (π (some i) v) (hπ (some i) v)
        (π none v) (hπ none v) e.toLinearEquiv (fun g x => LinearMap.congr_fun (e.isIntertwining' g) x)]
  have hs : HasSum (fun i => (c (some i) : ℂ)) (c none : ℂ) := by
    simpa only [mul_assoc, mul_inv_cancel₀ hn, mul_one] using hsum.mul_right (t none f)⁻¹
  simpa using Complex.hasSum_re hs

/-- A nonzero source weight supplies at least one contributor. -/
theorem exists_contributor (h : HasKPWeightedRow c μ π hπ) (hi : ∀ i v, (π i v).IsIrreducible)
    (hc : c none ≠ 0) : ∃ i, c (some i) ≠ 0 ∧ ∀ v, Nonempty ((π (some i) v).Equiv (π none v)) := by
  obtain ⟨he, hs⟩ := h.recover hi
  by_contra hn
  have hz (i : I) : c (some i) = 0 := by
    by_contra hi'
    exact hn ⟨i, hi', he i hi'⟩
  simp only [hz, Nat.cast_zero] at hs
  exact hc (Nat.cast_eq_zero.mp (hs.unique hasSum_zero))

/-- A single contributor of full positive weight is the only contributor. -/
theorem unique_of_full_weight (h : HasKPWeightedRow c μ π hπ) (hi : ∀ i v, (π i v).IsIrreducible)
    {i j : I} (hi' : c (some i) = c none) (hj : c (some j) ≠ 0) : j = i := by
  by_contra hne
  have hs := (h.recover hi).2
  have hle := hs.summable.sum_le_tsum ({j, i} : Finset I) (fun k _ => Nat.cast_nonneg _)
  rw [hs.tsum_eq] at hle
  simp only [Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton, hi',
    add_le_iff_nonpos_left] at hle
  exact (not_lt_of_ge hle) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj))

end HasKPWeightedRow
end Langlands.KazhdanPatterson
