import Langlands.Endoscopy.CoTempered.ComponentCells
import Langlands.Representation.Geometric.ClosedSubgroupDefinitions
import Langlands.Representation.Aubert.CorrectedOrbitCutIntegrals

/-! # Saturating an ordered double-coset filtration under the component action -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.Support
open Induction Geometric Langlands.Aubert.Twisted
open QuotientIntegration (leftQuotientHomeomorph)
universe g i v w r u

namespace Saturation
variable {G : Type g} [Group G] [TopologicalSpace G] {K : Subgroup G}
    {Q P : Subgroup K} {n : ℕ}
    (d : OrderedDoubleCosets Q P n) (θ : K ≃ₜ* K)
    (hQ : ∀ x, θ x ∈ Q ↔ x ∈ Q) (hP : ∀ x, θ x ∈ P ↔ x ∈ P)
    (hi : Function.Involutive θ)

local notation "τ" => leftQuotientHomeomorph θ Q Q hQ

/-- Add to each initial open its translate by the component involution. -/
def opens (j : Fin (n + 1)) : Set (LeftQuotient Q) :=
  d.initialOrbits j ∪ (τ) ⁻¹' d.initialOrbits j

theorem monotone : Monotone (opens d θ hQ) := fun _ _ hj =>
  Set.union_subset_union (d.initialOrbits_monotone hj)
    (Set.preimage_mono (d.initialOrbits_monotone hj))

theorem zero : opens d θ hQ 0 = ∅ := by simp [opens, d.initialOrbits_zero]

theorem last : opens d θ hQ (Fin.last n) = Set.univ := by simp [opens, d.initialOrbits_top]

theorem isOpen (j) : IsOpen (opens d θ hQ j) :=
  (d.initial_open j).union ((d.initial_open j).preimage (τ).continuous)

private theorem initial_stable (j) : Stable P (d.initialOrbits j) := by
  intro p x h
  have h' := d.initialOrbits_right_invariant j p⁻¹ h
  change quotientMap Q (x * p.val * p.val⁻¹) ∈ d.initialOrbits j at h'
  simpa only [mul_inv_cancel_right] using h'

include hP in
private theorem translate_stable (j) : Stable P ((τ) ⁻¹' d.initialOrbits j) := by
  intro p x h
  change quotientMap Q (θ (x * p.val)) ∈ d.initialOrbits j at h
  rw [map_mul] at h
  exact initial_stable d j ⟨θ p.val, (hP _).mpr p.property⟩ (θ x) h

include hP in
theorem stable (j) : Stable P (opens d θ hQ j) :=
  fun p x h => h.imp (initial_stable d j p x) (translate_stable d θ hQ hP j p x)

include hi in
private theorem moves_union (j k : Fin (n + 1)) :
    Moves θ (d.initialOrbits j ∪ (τ) ⁻¹' d.initialOrbits k)
      (d.initialOrbits k ∪ (τ) ⁻¹' d.initialOrbits j) := by
  intro x h
  rcases h with h | h
  · exact Or.inr h
  · change quotientMap Q (θ (θ x)) ∈ d.initialOrbits k at h
    exact Or.inl (hi x ▸ h)

include hi in
theorem moves (j) : Moves θ (opens d θ hQ j) (opens d θ hQ j) :=
  moves_union d θ hQ hi j j

/-- Fixedness can be tested at the chosen representative of the orbit. -/
def IsFixed (j : Fin n) : Prop :=
  quotientMap Q (θ (d.representative j)⁻¹) ∈ cosetOrbit Q P (d.representative j)

include hP in
private theorem fixed_of_overlap (j : Fin n) (x : LeftQuotient Q)
    (hx : x ∈ cosetOrbit Q P (d.representative j))
    (ht : (τ) x ∈ cosetOrbit Q P (d.representative j)) : IsFixed d θ j := by
  obtain ⟨p, rfl⟩ := hx
  let a : P := ⟨θ p.val, (hP _).mpr p.property⟩
  have h := cosetOrbit_right_invariant Q P (d.representative j) a⁻¹ ht
  change quotientMap Q (θ ((d.representative j)⁻¹ * p.val) * (θ p.val)⁻¹) ∈ _ at h
  rw [map_mul, mul_inv_cancel_right] at h
  exact h

private theorem mem_orbit (j : Fin n) {x : LeftQuotient Q}
    (h : x ∈ d.initialOrbits j.succ) (h' : x ∉ d.initialOrbits j.castSucc) :
    x ∈ cosetOrbit Q P (d.representative j) := by
  obtain ⟨k, hk, hx⟩ := h
  have hne : ¬ k.val < j.val := fun h₁ => h' ⟨k, h₁, hx⟩
  have e : k = j := Fin.ext (by simp only [Fin.val_succ] at hk; omega)
  exact e ▸ hx

include hP in
private theorem mem_translate (j : Fin n) (h : IsFixed d θ j) {x : LeftQuotient Q}
    (hx : x ∈ cosetOrbit Q P (d.representative j)) :
    (τ) x ∈ cosetOrbit Q P (d.representative j) := by
  obtain ⟨p, rfl⟩ := hx
  change quotientMap Q (θ ((d.representative j)⁻¹ * p.val)) ∈ _
  rw [map_mul]
  exact cosetOrbit_right_invariant Q P (d.representative j) ⟨θ p.val, (hP _).mpr p.property⟩ h

private theorem not_mem_lower (j : Fin n) {x : LeftQuotient Q}
    (hx : x ∈ cosetOrbit Q P (d.representative j)) : x ∉ d.initialOrbits j.castSucc := by
  rintro ⟨k, hk, hkx⟩
  exact Set.disjoint_left.mp (d.disjoint (show k ≠ j from ne_of_lt hk)) hkx hx

include hi hP in
/-- At a fixed index the difference of the two saturated opens is precisely
the original orbit. -/
theorem fixed_diff (j : Fin n) (h : IsFixed d θ j) :
    opens d θ hQ j.succ \ opens d θ hQ j.castSucc = cosetOrbit Q P (d.representative j) := by
  ext x
  constructor
  · rintro ⟨hx, hl⟩
    rcases hx with hx | hx
    · exact mem_orbit d j hx (fun hx' => hl (Or.inl hx'))
    · have h' := mem_translate d θ hQ hP j h (x := (τ) x)
        (mem_orbit d j hx (fun hx' => hl (Or.inr hx')))
      obtain ⟨y, rfl⟩ := Quotient.exists_rep x
      change quotientMap Q (θ (θ y)) ∈ _ at h'
      rw [hi y] at h'
      exact h'
  · intro hx
    refine ⟨Or.inl ⟨j, Nat.lt_succ_self _, hx⟩, ?_⟩
    exact fun hl => hl.elim (not_mem_lower d j hx)
      (not_mem_lower d j (mem_translate d θ hQ hP j h hx))

include hi hP in
/-- At a nonfixed orbit the saturated step is a pair of exchanged opens.
The second occurrence of the pair is allowed to give a repeated step. -/
theorem paired (j : Fin n) (h : ¬ IsFixed d θ j) :
    PairedOpen P θ (opens d θ hQ j.castSucc) (opens d θ hQ j.succ) := by
  let a := j.castSucc
  let b := j.succ
  have hab : d.initialOrbits a ⊆ d.initialOrbits b :=
    d.initialOrbits_monotone (Fin.castSucc_le_succ j)
  have hst (k l) : Stable P (d.initialOrbits k ∪ (τ) ⁻¹' d.initialOrbits l) :=
    fun p x hx => hx.imp (initial_stable d k p x) (translate_stable d θ hQ hP l p x)
  have ho (k l) : IsOpen (d.initialOrbits k ∪ (τ) ⁻¹' d.initialOrbits l) :=
    (d.initial_open k).union ((d.initial_open l).preimage (τ).continuous)
  refine ⟨_, _, hst b a, hst a b, ho b a, ho a b, ?_, ?_,
    moves_union d θ hQ hi b a, moves_union d θ hQ hi a b⟩
  · ext x
    constructor
    · rintro ⟨hx, hy⟩
      by_cases h₁ : x ∈ d.initialOrbits a
      · exact Or.inl h₁
      by_cases h₂ : (τ) x ∈ d.initialOrbits a
      · exact Or.inr h₂
      exact (h (fixed_of_overlap d θ hQ hP j x (mem_orbit d j (hx.resolve_right h₂) h₁)
        (mem_orbit d j (hy.resolve_left h₁) h₂))).elim
    · rintro (hx | hx)
      · exact ⟨Or.inl (hab hx), Or.inl hx⟩
      · exact ⟨Or.inr hx, Or.inr (hab hx)⟩
  · ext x
    constructor
    · rintro ((hx | hx) | (hx | hx))
      · exact Or.inl hx
      · exact Or.inr (hab hx)
      · exact Or.inl (hab hx)
      · exact Or.inr hx
    · rintro (hx | hx)
      · exact Or.inl (Or.inl hx)
      · exact Or.inr (Or.inr hx)

end Saturation

section Application
variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {ι : Type i} [LinearOrder ι]
    {D : IndexTwo H} (C : IndexTwo.TerminalData D ι)
    (A : SmoothRep.{0,g,max g v} ℂ G) (s : Finset ι) (hs : s.map C.action.a.toEmbedding = s)
    {Q : Subgroup H} {V : Type r} [AddCommGroup V] [Module ℂ V]
    {σ : Representation ℂ Q V}
    (q : (SmoothRep.restrictSubgroup H A).representation.Equiv (smoothInduced Q σ))
    (hq : ∀ f x, eval Q σ (q f) (C.action.θ x) = 0 →
      eval Q σ (q (A.representation D.ε f)) x = 0)
    (hQ : ∀ x, C.action.θ x ∈ Q ↔ x ∈ Q)
    {n : ℕ} (d : OrderedDoubleCosets Q (C.P s) n)

open Saturation

theorem involutive : Function.Involutive C.action.θ := by
  intro x
  rw [C.conj, C.conj, D.conjugation_conjugation]

local notation "hP" => (fun x => Iff.symm (C.action.parabolic_of_eq hs x))
local notation "X" => opens d C.action.θ hQ
local notation "hX" => stable d C.action.θ hQ hP
local notation "hm" => monotone d C.action.θ hQ
local notation "hz" => zero d C.action.θ hQ
local notation "he" => last d C.action.θ hQ
local notation "hθ" => moves d C.action.θ hQ (involutive C)

/-- The support filtration made from any ordered double-coset cover by
adjoining the translates of its initial opens. -/
abbrev orderedFlag := flag C A s q X hX hm hz he

include hq in
theorem preserves_ordered (j) (f) (hf : f ∈ (orderedFlag C A s hs q hQ d).subrepresentation j) :
    A.representation D.ε f ∈ (orderedFlag C A s hs q hQ d).subrepresentation j :=
  preserves_flag C A s q X hX hm hz he C.action.θ hq hθ j f hf

/-- For any open-first order one needs identifications only at the fixed
representatives. All other steps supply exchanged pairs. -/
theorem models_of_order [CompactSpace (LeftQuotient Q)] (hclosed : IsClosed (Q : Set H))
    {α : Type w} (F : α → Piece.{g,u} H) (c : α ↪ Fin n)
    (index : ∀ j, IsFixed d C.action.θ j → j ∈ Set.range c)
    (fixed : ∀ a, Fixed C A s (orderedFlag C A s hs q hQ d) hs
      (preserves_ordered C A s hs q hq hQ d) (c a) (F a)) :
    Models C A s hs F :=
  models_of_opens C A s q X hX hm hz he C.action.θ hq hθ hclosed hs F c fixed
    (fun j hj => paired d C.action.θ hQ hP (involutive C) j (fun h => hj (index j h)))

end Application
end Langlands.Endoscopy.CoTempered.ComponentEuler.Support
