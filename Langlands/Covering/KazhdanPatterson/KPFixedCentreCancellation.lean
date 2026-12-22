import Langlands.Covering.KazhdanPatterson.KPFixedCentreLevelExtraction

/-! # Cancellation in a prescribed free type -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory HarmonicAnalysis
open scoped Classical

/-- For the selected type to be visible, require the ordinary trace to
vanish if the selected type differs from the target. -/
noncomputable def kpMismatchIndicator (P : Prop) (z : ℂ) : ℂ := if P ∨ z = 0 then 1 else 0

/-- Select any member of the family in its own compact open corner. Include
the target among the types to be excluded in case of inequivalence. -/
theorem HasKPTraceRealization.memberSelector {G I T : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : I → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (μ : Measure G) [μ.IsHaarMeasure] (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
    (hi : ρ.IsIrreducible) (π : ∀ i, Representation ℂ G (U i)) (hπ : ∀ i, IsAdmissible (π i))
    (hir : ∀ i, (π i).IsIrreducible) {A : T → ℂ} {C : T → I → ℂ}
    (j : I) (h : HasKPTraceRealization (fun f => Character.distribution μ ρ hρ f)
      (fun f i => Character.distribution μ (π i) (hπ i) f) A C) :
    HasKPLevelSelector (fun f i => Character.distribution μ (π i) (hπ i) f)
      (fun t => kpMismatchIndicator (Nonempty ((π j).Equiv ρ)) (A t)) C
      (fun i => Nonempty ((π i).Equiv (π j))) := by
  let τ := kpWithSource ρ π
  have ha (i : Option I) : IsAdmissible (τ i) := by
    cases i with
    | none => exact hρ
    | some j => exact hπ j
  have ht (i : Option I) : (τ i).IsIrreducible := by
    cases i with
    | none => exact hi
    | some j => exact hir j
  obtain ⟨g,d,hd,hg,sel⟩ := exists_kpCornerSelector μ τ ha ht (some j)
  obtain ⟨z,hz,test⟩ := h
  refine ⟨g,?_⟩
  intro s
  let L := (insert none (insert (some j) (s.image some))).filter fun i => d i ≠ 0
  have hj : some j ∈ L := Finset.mem_filter.mpr ⟨by simp,hd⟩
  obtain ⟨f,hf,hs⟩ := sel L hj (fun i hi => (Finset.mem_filter.mp hi).2)
  obtain ⟨u,hu,htr⟩ := test f
  have hpos (i : I) (hc : C u i ≠ 0) : d (some i) ≠ 0 := by
    intro he
    exact hc ((htr i).symm.trans (hf (some i) he))
  refine ⟨u,?_,?_,?_,?_⟩
  · have hn : Nonempty ((π j).Equiv ρ) ∨ A u = 0 := by
      refine or_iff_not_imp_left.mpr fun he => ?_
      apply (mul_eq_zero.mp (hu.symm.trans ?_)).resolve_left hz
      by_cases h0 : d none = 0
      · exact hf none h0
      have hmem : none ∈ L := Finset.mem_filter.mpr ⟨by simp,h0⟩
      have hne : ¬ Nonempty ((τ none).Equiv (τ (some j))) := fun ⟨e⟩ => he ⟨e.symm⟩
      exact (hs none hmem).trans (ite_eq_right hne)
    simp [kpMismatchIndicator,hn]
  · intro i hc
    exact (hg (some i)).trans_ne (Nat.cast_ne_zero.mpr (hpos i hc))
  · rintro i ⟨e⟩
    rw [← htr i]
    change Character.distribution μ (π i) (hπ i) f ≠ 0
    rw [Character.distribution_eq_of_equivariant μ (π i) (hπ i) (π j) (hπ j)
      e.toLinearEquiv (fun x y => LinearMap.congr_fun (e.isIntertwining' x) y)]
    have he : Nonempty ((τ (some j)).Equiv (τ (some j))) := ⟨.refl _⟩
    exact ((hs _ hj).trans (ite_eq_left he)).trans_ne (Nat.cast_ne_zero.mpr hd)
  · intro i hi' hc
    have hmem : some i ∈ L := Finset.mem_filter.mpr ⟨by simp [hi'],hpos i hc⟩
    by_contra he
    exact hc ((htr i).symm.trans ((hs _ hmem).trans (ite_eq_right he)))

/-- In a zero sum the direction of any nonzero term has a strictly
negative real projection from another term. -/
theorem kpNegativeRatio {I : Type} {f : I → ℂ} (hs : HasSum f 0) (i : I) (hi : f i ≠ 0) :
    ∃ j, f j ≠ 0 ∧ (f j / f i).re < 0 := by
  by_contra! hp
  have hr : HasSum (fun j => (f j / f i).re) 0 := by
    simpa [div_eq_mul_inv] using Complex.hasSum_re (hs.mul_right (f i)⁻¹)
  have h := le_hasSum hr i fun j _ => by
    by_cases hj : f j = 0
    · simp [hj]
    exact hp j hj
  norm_num [hi] at h


variable {I S : Type} {G : S → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
    [∀ v, IsTopologicalGroup (G v)] [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)]
    [∀ v, TotallyDisconnectedSpace (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {U : I → S → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    {μ : ∀ v, Measure (G v)} [∀ v, (μ v).IsHaarMeasure]
    {π : ∀ i v, Representation ℂ (G v) (U i v)} {hπ : ∀ i v, IsAdmissible (π i v)}
    {T : S → Type} (A : ∀ v, T v → ℂ) (B : ∀ v, T v → SchwartzBruhat (G v))
    {a b : S} (u : T a) (y : T b)
set_option quotPrecheck false
local notation "tr" => fun v f i => Character.distribution (μ v) (π i v) (hπ i v) f

local notation "C" => fun v t => (tr) v (B v t)

/-- If a contributing member differs from the target at a free place, another
member with all the same types outside `b` must cancel it at `b`. -/
theorem HasKPFiniteTestLists.cancellation [Fintype S] (hab : b ≠ a)
    (h : HasKPFiniteTestLists μ π hπ a b (B a u) (B b y))
    (hir : ∀ i v, (π i v).IsIrreducible)
    {V : S → Type} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
    (ρ : ∀ v, Representation ℂ (G v) (V v)) (hρ : ∀ v, IsAdmissible (ρ v))
    (hiρ : ∀ v, (ρ v).IsIrreducible)
    (hr : ∀ v, v ≠ a → v ≠ b → HasKPTraceRealization
      (fun f => Character.distribution (μ v) (ρ v) (hρ v) f) ((tr) v) (A v) ((C) v))
    (ha : ∀ j, (C) a u j ≠ 0 → Nonempty ((π j a).Equiv (ρ a)))
    {z : ℂ} (hz : z ≠ 0)
    (hs : ∀ t : ∀ v, T v, HasSum (fun i => z * ∏ v, (C) v (t v) i) (∏ v, A v (t v)))
    (i : I) (hu : (C) a u i ≠ 0) (hy : (C) b y i ≠ 0)
    (hm : ∃ v, v ≠ a ∧ v ≠ b ∧ ¬ Nonempty ((π i v).Equiv (ρ v))) :
    ∃ j, (C) a u j ≠ 0 ∧ (C) b y j ≠ 0 ∧
      (∀ v, v ≠ b → Nonempty ((π j v).Equiv (π i v))) ∧
      ¬ Nonempty ((π j b).Equiv (π i b)) ∧ ((C) b y j / (C) b y i).re < 0 := by
  let P := fun v (j : I) => Nonempty ((π j v).Equiv (π i v))
  let D := fun v (t : T v) => kpMismatchIndicator
    (v = a ∨ v = b ∨ Nonempty ((π i v).Equiv (ρ v))) (A v t)
  have hsel (v : S) (hva : v ≠ a) (hvb : v ≠ b) :
      HasKPLevelSelector ((tr) v) (D v) ((C) v) (P v) := by
    have hd : D v = fun t => kpMismatchIndicator (Nonempty ((π i v).Equiv (ρ v))) (A v t) := by
      simp only [D,hva,hvb,false_or]
    rw [hd]
    exact (hr v hva hvb).memberSelector (μ v) (ρ v) (hρ v) (hiρ v) (fun j => π j v)
      (fun j => hπ j v) (fun j => hir j v) i
  obtain ⟨t,_,htb,ht,_,he⟩ := h.isolate D B P u y hab (by simp [D,kpMismatchIndicator])
    (by simp [D,kpMismatchIndicator]) hsel
  obtain ⟨v,hva,hvb,hne⟩ := hm
  have hv : A v (t v) = 0 := by
    by_contra hn
    exact ht v (by simp [D,kpMismatchIndicator,hva,hvb,hne,hn])
  have hsum := hs t
  rw [Finset.prod_eq_zero (Finset.mem_univ v) hv] at hsum
  have hti := (he i).mpr ⟨hu,hy,fun _ _ _ => ⟨.refl _⟩⟩
  obtain ⟨j,hj,hneg⟩ := kpNegativeRatio hsum i (mul_ne_zero hz
    (Finset.prod_ne_zero_iff.mpr (fun w _ => hti w)))
  obtain ⟨hju,hjy,hjP⟩ := (he j).mp fun w =>
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hj) w (Finset.mem_univ w)
  have hfree (w : S) (hwb : w ≠ b) : Nonempty ((π j w).Equiv (π i w)) := by
    by_cases hwa : w = a
    · subst w
      obtain ⟨f⟩ := ha j hju
      obtain ⟨g⟩ := ha i hu
      exact ⟨f.trans g.symm⟩
    exact hjP w hwa hwb
  have heq (w : S) (hw : Nonempty ((π j w).Equiv (π i w))) :
      (C) w (t w) j = (C) w (t w) i := by
    obtain ⟨f⟩ := hw
    change Character.distribution (μ w) (π j w) (hπ j w) (B w (t w)) = _
    rw [Character.distribution_eq_of_equivariant (μ w) (π j w) (hπ j w) (π i w) (hπ i w)
      f.toLinearEquiv (fun x y => LinearMap.congr_fun (f.isIntertwining' x) y)]
  have hrest : (∏ w ∈ Finset.univ.erase b, (C) w (t w) j) =
      ∏ w ∈ Finset.univ.erase b, (C) w (t w) i := by
    refine Finset.prod_congr rfl fun w hw => heq w (hfree w (Finset.mem_erase.mp hw).1)
  have hnr : (∏ w ∈ Finset.univ.erase b, (C) w (t w) i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ => hti w
  rw [mul_div_mul_left _ _ hz, ← Finset.mul_prod_erase _ _ (Finset.mem_univ b),
    ← Finset.mul_prod_erase _ (fun w => (C) w (t w) i) (Finset.mem_univ b), hrest,
    mul_div_mul_right _ _ hnr, htb] at hneg
  refine ⟨j,hju,hjy,hfree,?_,hneg⟩
  intro hf
  have he' := heq b hf
  rw [htb] at he'
  rw [he',div_self hy] at hneg
  norm_num at hneg

end Langlands.KazhdanPatterson
