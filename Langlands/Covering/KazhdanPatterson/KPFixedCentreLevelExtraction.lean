import Langlands.Covering.KazhdanPatterson.KPFixedCentreLevelSector
import Langlands.Covering.KazhdanPatterson.KPFixedCentreFreeTrace
import Langlands.Covering.KazhdanPatterson.KPFixedCentreWeightedRow
import Langlands.Covering.KazhdanPatterson.KPFixedCentreAuxiliaryFamily

/-! # Isolating the free types using fixed compact open levels -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory HarmonicAnalysis
open scoped Classical

/-- A single initial test controls the support of all subsequent selectors.
Each selector detects the source and all desired indices, and excludes an
arbitrary finite list of undesired indices. -/
def HasKPLevelSelector {X T I : Type} (B : X → I → ℂ) (A : T → ℂ) (C : T → I → ℂ)
    (P : I → Prop) : Prop :=
  ∃ g, ∀ s : Finset I, ∃ u, A u ≠ 0 ∧ (∀ i, C u i ≠ 0 → B g i ≠ 0) ∧
    (∀ i, P i → C u i ≠ 0) ∧ ∀ i ∈ s, C u i ≠ 0 → P i

/-- Trace realization for an arbitrary family gives selectors with a
common initial test, the identity of a compact open Hecke corner. -/
theorem HasKPTraceRealization.levelSelector {G I T : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {V : Type} [AddCommGroup V] [Module ℂ V]
    {U : I → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (μ : Measure G) [μ.IsHaarMeasure] (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
    (hi : ρ.IsIrreducible) (π : ∀ i, Representation ℂ G (U i)) (hπ : ∀ i, IsAdmissible (π i))
    (hir : ∀ i, (π i).IsIrreducible) {A : T → ℂ} {C : T → I → ℂ}
    (h : HasKPTraceRealization (fun f => Character.distribution μ ρ hρ f)
      (fun f i => Character.distribution μ (π i) (hπ i) f) A C) :
    HasKPLevelSelector (fun f i => Character.distribution μ (π i) (hπ i) f) A C
      (fun i => Nonempty ((π i).Equiv ρ)) := by
  let τ := kpWithSource ρ π
  have ha (i : Option I) : IsAdmissible (τ i) := by
    cases i with
    | none => exact hρ
    | some j => exact hπ j
  have ht (i : Option I) : (τ i).IsIrreducible := by
    cases i with
    | none => exact hi
    | some j => exact hir j
  obtain ⟨g,d,hd,hg,sel⟩ := exists_kpCornerSelector μ τ ha ht none
  obtain ⟨z,_,test⟩ := h
  refine ⟨g,?_⟩
  intro s
  let L := insert none ((s.image some).filter fun i => d i ≠ 0)
  have hn : none ∈ L := Finset.mem_insert_self _ _
  have hL : ∀ i ∈ L, d i ≠ 0 := by
    intro i hi'
    rcases Finset.mem_insert.mp hi' with rfl | hi'
    · exact hd
    · exact (Finset.mem_filter.mp hi').2
  obtain ⟨f,hf,hs⟩ := sel L hn hL
  have h0 : Character.distribution μ ρ hρ f ≠ 0 := by
    have he : Nonempty ((τ none).Equiv (τ none)) := ⟨.refl _⟩
    exact ((hs none hn).trans (ite_eq_left he)).trans_ne (Nat.cast_ne_zero.mpr hd)
  obtain ⟨u,hu,htr⟩ := test f
  have hpos (i : I) (hc : C u i ≠ 0) : d (some i) ≠ 0 := by
    intro he
    exact hc ((htr i).symm.trans (hf (some i) he))
  refine ⟨u,right_ne_zero_of_mul (hu.symm.trans_ne h0),?_,?_,?_⟩
  · intro i hc
    exact (hg (some i)).trans_ne (Nat.cast_ne_zero.mpr (hpos i hc))
  · rintro i ⟨e⟩
    rw [← htr i]
    change Character.distribution μ (π i) (hπ i) f ≠ 0
    rw [Character.distribution_eq_of_equivariant μ (π i) (hπ i) ρ hρ e.toLinearEquiv
      (fun x y => LinearMap.congr_fun (e.isIntertwining' x) y)]
    exact h0
  · intro i hi' hc
    have hmem : some i ∈ L := Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem some hi', hpos i hc⟩)
    by_contra he
    exact hc ((htr i).symm.trans ((hs _ hmem).trans (ite_eq_right he)))

variable {I S : Type} {G : S → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
    [∀ v, IsTopologicalGroup (G v)] [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)]
    [∀ v, TotallyDisconnectedSpace (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {U : I → S → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    {μ : ∀ v, Measure (G v)} [∀ v, (μ v).IsHaarMeasure]
    {π : ∀ i v, Representation ℂ (G v) (U i v)} {hπ : ∀ i v, IsAdmissible (π i v)}
    {T : S → Type} (A : ∀ v, T v → ℂ) (B : ∀ v, T v → SchwartzBruhat (G v))
    (P : S → I → Prop) {a b : S} (u : T a) (y : T b)
set_option quotPrecheck false
local notation "tr" => fun v f i => Character.distribution (μ v) (π i v) (hπ i v) f

/-- One tuple detects exactly the desired part of the spectrum with the
two prescribed nonzero auxiliary factors. Its joint support is finite. -/
theorem HasKPFiniteTestLists.isolate (hab : b ≠ a) (hu : A a u ≠ 0) (hy : A b y ≠ 0)
    (h : HasKPFiniteTestLists μ π hπ a b (B a u) (B b y))
    (hsel : ∀ v, v ≠ a → v ≠ b → HasKPLevelSelector ((tr) v) (A v)
      (fun t => (tr) v (B v t)) (P v)) :
    ∃ t : ∀ v, T v, t a = u ∧ t b = y ∧ (∀ v, A v (t v) ≠ 0) ∧
      {i | ∀ v, (tr) v (B v (t v)) i ≠ 0}.Finite ∧
      ∀ i, (∀ v, (tr) v (B v (t v)) i ≠ 0) ↔
        (tr) a (B a u) i ≠ 0 ∧ (tr) b (B b y) i ≠ 0 ∧ ∀ v, v ≠ a → v ≠ b → P v i := by
  have step (v : S) : ∃ g : SchwartzBruhat (G v), ∀ L : Finset I, ∃ x : T v,
      (∀ e : v = a, (e ▸ x : T a) = u) ∧ (∀ e : v = b, (e ▸ x : T b) = y) ∧ A v x ≠ 0 ∧
      (v ≠ a → v ≠ b → ∀ i, (tr) v (B v x) i ≠ 0 → (tr) v g i ≠ 0) ∧
      (v ≠ a → v ≠ b → ∀ i, P v i → (tr) v (B v x) i ≠ 0) ∧
      (v ≠ a → v ≠ b → ∀ i ∈ L, (tr) v (B v x) i ≠ 0 → P v i) := by
    by_cases ea : v = a
    · subst v
      exact ⟨0, fun _ => ⟨u,fun _ => rfl,fun e => (hab e.symm).elim,hu,
        fun e => (e rfl).elim,fun e => (e rfl).elim,fun e => (e rfl).elim⟩⟩
    by_cases eb : v = b
    · subst v
      exact ⟨0, fun _ => ⟨y,fun e => (hab e).elim,fun _ => rfl,hy,
        fun _ e => (e rfl).elim,fun _ e => (e rfl).elim,fun _ e => (e rfl).elim⟩⟩
    obtain ⟨g,hg⟩ := hsel v ea eb
    refine ⟨g,?_⟩
    intro L
    obtain ⟨x,hx,h1,h2,h3⟩ := hg L
    exact ⟨x,fun e => (ea e).elim,fun e => (eb e).elim,hx,fun _ _ => h1,fun _ _ => h2,fun _ _ => h3⟩
  choose g hg using step
  have hfin := h (fun v => {g v})
  choose t ha hb hn h1 h2 h3 using fun v => hg v hfin.toFinset
  have ea : t a = u := ha a rfl
  have eb : t b = y := hb b rfl
  have mem (i) (hi : ∀ v, (tr) v (B v (t v)) i ≠ 0) : i ∈ hfin.toFinset := by
    apply hfin.mem_toFinset.mpr
    exact ⟨ea ▸ hi a, eb ▸ hi b, fun v hva hvb => ⟨g v, Finset.mem_singleton_self _, h1 v hva hvb i (hi v)⟩⟩
  refine ⟨t,ea,eb,hn,hfin.subset (fun i hi => hfin.mem_toFinset.mp (mem i hi)),?_⟩
  intro i
  constructor
  · intro hi
    exact ⟨ea ▸ hi a, eb ▸ hi b, fun v hva hvb => h3 v hva hvb i (mem i hi) (hi v)⟩
  · rintro ⟨hu',hy',hp⟩ v
    by_cases hva : v = a
    · subst v; rw [ea]; exact hu'
    by_cases hvb : v = b
    · subst v; rw [eb]; exact hy'
    exact h2 v hva hvb i (hp v hva hvb)

/-- Arbitrary complex weights suffice for existence once the fixed-level
finiteness and the local selectors are known. -/
theorem HasKPFiniteTestLists.extract [Fintype S] (hab : b ≠ a) (hu : A a u ≠ 0) (hy : A b y ≠ 0)
    (h : HasKPFiniteTestLists μ π hπ a b (B a u) (B b y))
    (hsel : ∀ v, v ≠ a → v ≠ b → HasKPLevelSelector ((tr) v) (A v)
      (fun t => (tr) v (B v t)) (P v)) (z : I → ℂ)
    (hs : ∀ t : ∀ v, T v, HasSum (fun i => z i * ∏ v, (tr) v (B v (t v)) i) (∏ v, A v (t v))) :
    ∃ i, z i ≠ 0 ∧ (tr) a (B a u) i ≠ 0 ∧ (tr) b (B b y) i ≠ 0 ∧ ∀ v, v ≠ a → v ≠ b → P v i := by
  obtain ⟨t,_,_,hn,_,he⟩ := h.isolate A B P u y hab hu hy hsel
  have hne : ∏ v, A v (t v) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => hn v
  by_contra! he'
  apply hne
  apply (hs t).unique
  refine hasSum_zero.congr_fun fun i => ?_
  by_cases hi : z i = 0
  · rw [hi,zero_mul]
  by_contra hx
  have hv : ∀ v, (tr) v (B v (t v)) i ≠ 0 := fun v =>
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx) v (Finset.mem_univ v)
  obtain ⟨h1,h2,h3⟩ := (he i).mp hv
  obtain ⟨v,hva,hvb,hp⟩ := he' i hi h1 h2
  exact hp (h3 v hva hvb)

end Langlands.KazhdanPatterson
