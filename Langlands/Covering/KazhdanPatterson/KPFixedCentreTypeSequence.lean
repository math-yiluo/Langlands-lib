import Langlands.Covering.KazhdanPatterson.KPFixedCentreWeightedSelection

/-! # Proportionality or infinitely many different exceptional types -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.KazhdanPatterson
open HarmonicAnalysis
open scoped Classical

variable {G : Type} [TopologicalSpace G] {L : Set G} {ψ φ : Distribution G}

/-- The restriction of the second distribution to the locus is a nonzero
multiple of the first, which itself has nonzero restriction. -/
def HasKPTraceRay (L : Set G) (ψ φ : Distribution G) : Prop :=
  (∃ t : SchwartzBruhat G, Function.support t ⊆ L ∧ ψ t ≠ 0) ∧
    ∃ z : ℂ, z ≠ 0 ∧ ∀ t : SchwartzBruhat G, Function.support t ⊆ L → φ t = z * ψ t

theorem HasKPTraceRay.of_detection (hd : ∃ t : SchwartzBruhat G, Function.support t ⊆ L ∧ ψ t ≠ 0)
    (h : ∀ t : SchwartzBruhat G, Function.support t ⊆ L → ψ t ≠ 0 → φ t ≠ 0) :
    HasKPTraceRay L ψ φ := by
  refine ⟨hd,?_⟩
  obtain ⟨u,hu,hn⟩ := hd
  have hn' := h u hu hn
  refine ⟨φ u / ψ u,div_ne_zero hn' hn,?_⟩
  intro t ht
  let c := φ t / φ u
  have hsub : Function.support (t - c • u) ⊆ L := by
    intro g hg
    by_contra hg'
    have ht' : t g = 0 := Classical.byContradiction fun h' => hg' (ht h')
    have hu' : u g = 0 := Classical.byContradiction fun h' => hg' (hu h')
    exact hg (show t g - c • u g = 0 by rw [ht',hu',smul_zero,sub_zero])
  have he : ψ (t - c • u) = 0 := by
    by_contra ne
    exact h _ hsub ne (by rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn',sub_self])
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at he
  rw [he]
  dsimp only [c]
  field_simp

variable {I V : Type} {M : I → V → Prop} {E : V → I → I → Prop}
  {P B : I → Prop} {Y : Finset V} {w : V}

/-- The matches are constant along the sequence and include all places
outside `Y`. At each mismatch other than `w` the types are pairwise distinct. -/
def HasKPTypeSequence (Y : Finset V) (w : V) (M : I → V → Prop) (E : V → I → I → Prop)
    (P : I → Prop) : Prop :=
  ∃ f : ℕ → I, (∀ k, P (f k) ∧ ∀ v ∉ Y, M (f k) v) ∧
    (∀ k v, M (f k) v ↔ M (f 0) v) ∧
    ∀ v, v ≠ w → ¬ M (f 0) v → Pairwise fun i j => ¬ E v (f i) (f j)

/-- First choose each index against the list of earlier ones, then pass
to an infinite subsequence of constant match pattern. -/
theorem HasKPTypeSequence.of_lists (hsym : ∀ v i j, E v i j → E v j i)
    (h : ∀ s : Finset I, ∃ i, (P i ∧ ∀ v ∉ Y, M i v) ∧
      ∀ v, v ≠ w → (∃ j ∈ s, E v i j) → M i v) : HasKPTypeSequence Y w M E P := by
  let R := fun j i => ∀ v, v ≠ w → E v i j → M i v
  have hex (s : Finset I) : ∃ i, (P i ∧ ∀ v ∉ Y, M i v) ∧ ∀ j ∈ s, R j i := by
    obtain ⟨i,hi,hm⟩ := h s
    exact ⟨i,hi,fun j hj v hv he => hm v hv ⟨j,hj,he⟩⟩
  obtain ⟨g,hg,hr⟩ := exists_seq_of_forall_finset_exists (fun i => P i ∧ ∀ v ∉ Y, M i v)
    R (fun s _ => hex s)
  let color := fun k => Finset.univ.filter (fun v : Y => M (g k) v.val)
  obtain ⟨c,hc⟩ := Finite.exists_infinite_fiber color
  let e := Infinite.natEmbedding (color ⁻¹' {c})
  let t := fun k => (e k).val
  have ht (k) : color (t k) = c := (e k).property
  have same (k v) : M (g (t k)) v ↔ M (g (t 0)) v := by
    by_cases hv : v ∈ Y
    · have he : (⟨v,hv⟩ : Y) ∈ color (t k) ↔ (⟨v,hv⟩ : Y) ∈ color (t 0) := by rw [ht k,ht 0]
      simpa only [color,Finset.mem_filter,Finset.mem_univ,true_and] using he
    exact iff_of_true ((hg _).2 v hv) ((hg _).2 v hv)
  refine ⟨fun k => g (t k),fun k => hg _,same,?_⟩
  intro v hv hne i j hij he
  have ht' : t i ≠ t j := fun heq => hij (e.injective (Subtype.ext heq))
  apply hne
  rcases lt_or_gt_of_ne ht' with hlt|hgt
  · exact (same j v).mp (hr _ _ hlt v hv (hsym _ _ _ he))
  exact (same i v).mp (hr _ _ hgt v hv he)

/-- Suppose that at most one eligible member satisfies `B`. If a test
and a finite list can force `B`, the selected member is unique. Otherwise
one fixed test detects a sequence outside `B`. -/
theorem kpTraceRay_or_typeSequence (χ : I → Distribution G)
    (hsym : ∀ v i j, E v i j → E v j i) (hrefl : ∀ v i, E v i i)
    (hu : ∀ i j, P i → P j → B i → B j → i = j)
    (hd : ∃ t : SchwartzBruhat G, Function.support t ⊆ L ∧ ψ t ≠ 0)
    (h : ∀ t : SchwartzBruhat G, Function.support t ⊆ L → ψ t ≠ 0 → ∀ s : Finset I,
      ∃ i, (P i ∧ χ i t ≠ 0 ∧ ∀ v ∉ Y, M i v) ∧ ∀ v, v ≠ w → (∃ j ∈ s, E v i j) → M i v) :
    (∃ i, P i ∧ B i ∧ (∀ v, v ≠ w → M i v) ∧ HasKPTraceRay L ψ (χ i)) ∨
    ∃ t : SchwartzBruhat G, Function.support t ⊆ L ∧ ψ t ≠ 0 ∧
      HasKPTypeSequence Y w M E (fun i => P i ∧ ¬ B i ∧ χ i t ≠ 0) := by
  by_cases hn : ∃ t : SchwartzBruhat G, Function.support t ⊆ L ∧ ψ t ≠ 0 ∧
      HasKPTypeSequence Y w M E (fun i => P i ∧ ¬ B i ∧ χ i t ≠ 0)
  · exact Or.inr hn
  left
  have force (t : SchwartzBruhat G) (ht : Function.support t ⊆ L) (hne : ψ t ≠ 0) (s : Finset I) :
      ∃ i, (P i ∧ B i ∧ χ i t ≠ 0) ∧ ∀ v, v ≠ w → (∃ j ∈ s, E v i j) → M i v := by
    by_contra hf
    apply hn
    refine ⟨t,ht,hne,HasKPTypeSequence.of_lists hsym ?_⟩
    intro u
    obtain ⟨i,⟨hi,hχ,hout⟩,hm⟩ := h t ht hne (s ∪ u)
    refine ⟨i,⟨⟨hi,?_,hχ⟩,hout⟩,?_⟩
    · intro hb
      apply hf
      refine ⟨i,⟨hi,hb,hχ⟩,?_⟩
      rintro v hv ⟨j,hj,he⟩
      exact hm v hv ⟨j,Finset.mem_union_left _ hj,he⟩
    rintro v hv ⟨j,hj,he⟩
    exact hm v hv ⟨j,Finset.mem_union_right _ hj,he⟩
  obtain ⟨u,hu',hnu⟩ := hd
  obtain ⟨i,⟨hi,hb,_⟩,_⟩ := force u hu' hnu ∅
  refine ⟨i,hi,hb,?_,HasKPTraceRay.of_detection ⟨u,hu',hnu⟩ ?_⟩
  · obtain ⟨j,⟨hj,hb',_⟩,hm⟩ := force u hu' hnu {i}
    obtain rfl := hu i j hi hj hb hb'
    exact fun v hv => hm v hv ⟨i,Finset.mem_singleton_self _,hrefl v i⟩
  intro t ht hn'
  obtain ⟨j,⟨hj,hb',hχ⟩,_⟩ := force t ht hn' ∅
  obtain rfl := hu i j hi hj hb hb'
  exact hχ

end Langlands.KazhdanPatterson
