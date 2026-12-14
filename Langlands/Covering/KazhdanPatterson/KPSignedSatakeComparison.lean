import Langlands.Covering.KazhdanPatterson.KPSatakeFibreSum
import Langlands.TraceFormula.BoundedWordMoments
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! # Isolating cuspidal terms of a signed comparison -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Automorphic Langlands.Unramified Langlands.TraceFormula
open Langlands.Correspondence
open IsDedekindDomain Filter NumberField KTheory GlobalClassFieldTheory.Reciprocity

private theorem extract_left {X Y W : Type*} {z : X ⊕ Y → W → ℂ} {c : X ⊕ Y → ℂ}
    (h : BoundedWordMoments z c) (y : Y) (L : X → Prop)
    (hx : ∀ x, c (.inl x) ≠ 0 → (L x ↔ z (.inl x) = z (.inr y)))
    (hy : ∀ y', c (.inr y') ≠ 0 → z (.inr y') = z (.inr y) → y' = y) :
    HasSum (fun x : {x // L x} => c (.inl x.val)) (-c (.inr y)) := by
  classical
  let s := {k | z k = z (.inr y)}
  let t := {x | L x}
  have hs : HasSum (s.indicator c) 0 :=
    hasSum_subtype_iff_indicator.mp (h.fibre (z (.inr y)))
  have hl : s.indicator c ∘ Sum.inl = t.indicator (c ∘ Sum.inl) := by
    funext x
    by_cases h0 : c (.inl x) = 0
    · simp [Set.indicator, h0]
    · simp [Set.indicator, t, s, hx x h0]
  have hr : HasSum (s.indicator c ∘ Sum.inr) (c (.inr y)) := by
    have he : c (.inr y) = (s.indicator c ∘ Sum.inr) y :=
      (Set.indicator_of_mem (show Sum.inr y ∈ s from rfl) c).symm
    rw [he]
    apply hasSum_single y
    · intro y' hne
      by_cases h0 : c (.inr y') = 0
      · simp [Set.indicator, h0]
      · exact Set.indicator_of_notMem (show Sum.inr y' ∉ s from fun hm => hne (hy y' h0 hm)) c
  have hb := hs.summable.comp_injective (Sum.inl_injective (β := Y))
  have he := (HasSum.sum (f := s.indicator c) hb.hasSum hr).unique hs
  have ht := hb.hasSum
  rw [eq_neg_of_add_eq_zero_left he, hl] at ht
  exact hasSum_subtype_iff_indicator.mpr ht

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {n r : ℕ} {e : ∀ v : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion}
  {V : Finset (Global.FinitePlace K)}

namespace KPSphericalCuspidalFamily

local notation "I" => KPSphericalCuspidalFamily n r e V
local notation "P" => ({v // v ∉ V} → Eigenvalues (r + 1))
local notation "C" => PositiveRankCuspidalClass K

/-- The positive-rank cuspidal class of a family member. -/
def cusp (i : I) : C := PositiveRankCuspidalClass.ofFixedRank i.val.1.isoClass

/-- Good-place scalar coordinates, with a choice of conjugation for each letter. -/
def heckeLetters (p : P) (w : {v // v ∉ V} × Fin (r + 2) × Bool) : ℂ :=
  let a := standardHeckeScalar (CompletionPadic.padicField w.1.val) (p w.1) w.2.1
  if w.2.2 then starRingEnd ℂ a else a

omit [CompactSpace (AdeleQuotient K)] in
theorem heckeLetters_injective :
    Function.Injective (heckeLetters (V := V) (r := r)) := by
  intro p q hpq
  funext w
  apply eq_of_standardHeckeScalar_eq (CompletionPadic.padicField w.val)
  exact fun j => congrFun hpq (w, j, false)

omit [CompactSpace (AdeleQuotient K)] in
theorem heckeLetters_bounded {T : Type} {u : T → P} {c : T → ℂ}
    (hb : ∀ (w : {v // v ∉ V}) (j : Fin (r + 2)), ∃ B : ℝ, ∀ k,
      ‖standardHeckeScalar (CompletionPadic.padicField w.val) (u k w) j‖ ≤ B)
    (hm : ∀ l, HasSum (fun k => c k * (List.map (heckeLetters (u k)) l).prod) 0) :
    BoundedWordMoments (heckeLetters ∘ u) c := by
  refine ⟨?_, ?_, hm⟩
  · rintro ⟨w, j, t⟩
    obtain ⟨B, hB⟩ := hb w j
    refine ⟨B, fun k => ?_⟩
    cases t <;> simpa [heckeLetters] using hB k
  · rintro ⟨w, j, t⟩
    refine ⟨(w, j, !t), fun k => ?_⟩
    cases t <;> simp [heckeLetters]

variable {X J W : Type}

/-- Identification of all designated parameters and of terms in the support
of the three coefficient families. -/
def TraceParameters (L : I → X → Prop) (Q : X → Prop)
    (b : X → ℂ) (a : C → ℂ) (d : J → ℂ) (u : X ⊕ C ⊕ J → P) : Prop :=
  (∀ i : I, u (.inr (.inl i.cusp)) = i.parameters) ∧
  (∀ i x, L i x ↔ Q x ∧ u (.inl x) = i.parameters) ∧
  (∀ x, b x ≠ 0 → Q x) ∧
  (∀ A, a A ≠ 0 → KPHasIsobaricParameters (V := V) (IsobaricData.ofCuspidal A)
    (u (.inr (.inl A)))) ∧
  ∀ j, d j ≠ 0 → ∃ k, k ≠ 1 ∧ ∃ f : Fin k → C,
    KPIsobaricBlockProduct (V := V) f (u (.inr (.inr j)))

/-- Signed word identities before grouping by parameter. The three types index
covering discrete terms, linear cuspidal classes and the remaining terms of
both signs. Only terms with nonzero weight require spectral identifications,
except that every designated class has its prescribed parameter. -/
def SignedComparison (L : I → X → Prop) (Q : X → Prop)
    (b : X → ℂ) (a : C → ℂ) (d : J → ℂ) (u : X ⊕ C ⊕ J → P) (z : P → W → ℂ) : Prop :=
  Function.Injective z ∧
  BoundedWordMoments (z ∘ u) (Sum.elim b (Sum.elim (-a) d)) ∧
  TraceParameters L Q b a d u

set_option maxHeartbeats 2600000

/-- In the fibre of a designated class, rigidity excludes every proper block
product and every different linear class. -/
theorem SignedComparison.fibre {L : I → X → Prop} {Q : X → Prop}
    {b : X → ℂ} {a : C → ℂ} {d : J → ℂ} {u : X ⊕ C ⊕ J → P} {z : P → W → ℂ}
    (h : SignedComparison L Q b a d u z) (i : I) :
    HasSum (fun x : {x // L i x} => b x.val) (a i.cusp) := by
  obtain ⟨hz, hm, hi, hL, hb, ha, hd⟩ := h
  have he (k) : (z ∘ u) k = (z ∘ u) (.inr (.inl i.cusp)) ↔ u k = i.parameters := by
    rw [Function.comp_apply, Function.comp_apply, hi, hz.eq_iff]
  have hh := extract_left hm (.inl i.cusp) (L i) (by
    intro x hx
    rw [he, hL, and_iff_right (hb x hx)]) (by
    intro y hy heq
    rw [he] at heq
    cases y with
    | inl A =>
      have hA : a A ≠ 0 := by
        change -a A ≠ 0 at hy
        exact neg_ne_zero.mp hy
      have hD : IsobaricData.ofCuspidal A = IsobaricData.ofCuspidal i.cusp := by
        apply (ha A hA).unique i.isobaric
        filter_upwards with v hv hw
        rw [heq]
      have hAi : A = i.cusp := by
        simpa only [IsobaricData.ofCuspidal, Multiset.singleton_inj] using hD
      rw [hAi]
    | inr j =>
      obtain ⟨k, hk, f, hf⟩ := hd j hy
      obtain ⟨w, -, hw⟩ := hf.separate_singleton hk i.isobaric ∅
      exact (hw (congrFun heq w)).elim)
  change HasSum (fun x : {x // L i x} => b x.val) (- -a i.cusp) at hh
  rwa [neg_neg] at hh

/-- Restrict to the union of the designated fibres. This preserves every
prescribed coefficient and gives both convergent spherical expansions. -/
theorem SignedComparison.expansion {L : I → X → Prop} {Q : X → Prop}
    {b : X → ℂ} {a : C → ℂ} {d : J → ℂ} {u : X ⊕ C ⊕ J → P} {z : P → W → ℂ}
    (h : SignedComparison L Q b a d u z) :
    ∃ (b' : X → ℂ) (l : IsobaricData K → ℂ),
      KPFiniteSatakeExpansion V r b' l (cusp (n := n) (e := e) (V := V)) parameters L ∧
      (∀ x, b' x ≠ 0 → ∃ i, L i x) ∧
      (∀ i x, L i x → b' x = b x) ∧
      ∀ i : I, l i.datum = a i.cusp := by
  classical
  have hf := h.fibre
  obtain ⟨-, hm, -, hL, -, -, -⟩ := h
  have hc : CompatibleFibres L := by
    constructor
    · intro i j x hi hj
      exact ((hL i x).mp hi).2.symm.trans ((hL j x).mp hj).2
    · intro i j hij
      funext x
      exact propext (by rw [hL, hL, hij])
  let s := {x | ∃ i, L i x}
  have hs : Summable b := hm.hasSum.summable.comp_injective Sum.inl_injective
  have hmem : ∀ x, s.indicator b x ≠ 0 → x ∈ s :=
    fun _ hx => Set.mem_of_indicator_ne_zero hx
  obtain ⟨l, hl, hsum, -⟩ := exists_satakeExpansion hc (hs.indicator s) hmem
  have he (i x) (hi : L i x) : s.indicator b x = b x :=
    Set.indicator_of_mem (show x ∈ s from ⟨i, hi⟩) b
  refine ⟨s.indicator b, l, hl, hmem, he, ?_⟩
  · intro i
    apply (hsum i).unique
    exact (hf i).congr_fun fun x => he i x.val x.property

/-- The good-place part of the ungrouped trace comparison for one fixed test.
The last sum is the covering correction minus the linear correction. -/
def WordTraceComparison (L : I → X → Prop) (Q : X → Prop)
    (b : X → ℂ) (a : C → ℂ) (d : J → ℂ) (u : X ⊕ C ⊕ J → P) : Prop :=
  (∀ (w : {v // v ∉ V}) (j : Fin (r + 2)), ∃ B : ℝ, ∀ k,
    ‖standardHeckeScalar (CompletionPadic.padicField w.val) (u k w) j‖ ≤ B) ∧
  (∀ l : List ({v // v ∉ V} × Fin (r + 2) × Bool),
    let F := fun k => (l.map (heckeLetters (u k))).prod
    ∃ s t : ℂ, HasSum (fun x => b x * F (.inl x)) s ∧
      HasSum (fun A => a A * F (.inr (.inl A))) t ∧
      HasSum (fun j => d j * F (.inr (.inr j))) (t - s)) ∧
  TraceParameters L Q b a d u

theorem WordTraceComparison.signed {L : I → X → Prop} {Q : X → Prop}
    {b : X → ℂ} {a : C → ℂ} {d : J → ℂ} {u : X ⊕ C ⊕ J → P}
    (h : WordTraceComparison L Q b a d u) : SignedComparison L Q b a d u heckeLetters := by
  obtain ⟨hb, hm, hrest⟩ := h
  refine ⟨heckeLetters_injective, heckeLetters_bounded hb ?_, hrest⟩
  intro l
  obtain ⟨s, t, hs, ht, hd⟩ := hm l
  let F := fun k => (l.map (heckeLetters (u k))).prod
  let c : X ⊕ C ⊕ J → ℂ := Sum.elim b (Sum.elim (-a) d)
  let g := fun k => c k * F k
  have ht' : HasSum ((g ∘ Sum.inr) ∘ Sum.inl) (-t) := by
    change HasSum (fun A => -a A * F (.inr (.inl A))) (-t)
    simp only [neg_mul]
    exact ht.neg
  have hh := HasSum.sum (f := g) hs (HasSum.sum (f := g ∘ Sum.inr) ht' hd)
  rwa [show s + (-t + (t - s)) = 0 by ring] at hh

end KPSphericalCuspidalFamily

end Langlands.KazhdanPatterson
