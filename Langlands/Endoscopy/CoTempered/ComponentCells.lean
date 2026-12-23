import Langlands.Endoscopy.CoTempered.ComponentSupport
import Langlands.Representation.Induction.CompactQuotientCutoff

/-! # Exchanged cells on a compact parabolic quotient -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.Support
open Induction Langlands.Aubert.Twisted
universe g i v w r u

section Cutoff
variable {K : Type g} [Group K] [TopologicalSpace K] [LocallyCompactSpace K]
    [NonarchimedeanGroup K] (Q : Subgroup K) (hQ : IsClosed (Q : Set K))
    {V : Type v} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ Q V)

include hQ in
private theorem compactOpen_between {S X : Set (LeftQuotient Q)}
    (hc : IsCompact S) (ho : IsOpen X) (h : S ⊆ X) :
    ∃ C : Set (LeftQuotient Q), IsCompact C ∧ IsOpen C ∧ S ⊆ C ∧ C ⊆ X := by
  classical
  choose U hUc hUo hy hUX using fun y : S =>
    exists_compactClopen_quotientNeighborhood Q hQ y.val X ho (h y.property)
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover U (fun y => (hUo y).isOpen)
    (fun y hyS => Set.mem_iUnion.mpr ⟨⟨y, hyS⟩, hy ⟨y, hyS⟩⟩)
  refine ⟨⋃ y ∈ t, U y, t.isCompact_biUnion (fun y _ => hUc y),
    isOpen_iUnion fun y => isOpen_iUnion fun _ => (hUo y).isOpen, ht, ?_⟩
  exact Set.iUnion_subset fun y => Set.iUnion_subset fun _ => hUX y

include hQ in
/-- Split a section supported on a union by cutting off on a compact open
neighborhood of the part of its support outside the second open. -/
theorem split_section [CompactSpace (LeftQuotient Q)] {X Y : Set (LeftQuotient Q)}
    (hx : IsOpen X) (hy : IsOpen Y) (f : SmoothFunctions Q σ)
    (hf : ∀ x, quotientMap Q x ∉ X ∪ Y → eval Q σ f x = 0) :
    ∃ k : SmoothFunctions Q σ, (∀ x, quotientMap Q x ∉ X → eval Q σ k x = 0) ∧
      (∀ x, quotientMap Q x ∉ Y → eval Q σ k x = eval Q σ f x) := by
  classical
  let S := quotientSupport Q (eval Q σ f) ∩ Yᶜ
  have hc : IsCompact S := ((isClosed_quotientSupport Q σ f).inter hy.isClosed_compl).isCompact
  have h : S ⊆ X := by
    rintro _ ⟨⟨x, hfx, rfl⟩, hxy⟩
    by_contra h₁
    exact hfx (hf x (fun h₂ => h₂.elim h₁ hxy))
  obtain ⟨C, hCc, hCo, hSC, hCX⟩ := compactOpen_between Q hQ hc hx h
  refine ⟨smoothQuotientCutoff Q σ C hCc hCo f, ?_, ?_⟩
  · intro x h₁
    rw [eval_smoothQuotientCutoff, ite_eq_right (fun h₂ => h₁ (hCX h₂))]
  · intro x h₁
    rw [eval_smoothQuotientCutoff]
    by_cases h₂ : eval Q σ f x = 0
    · simp [h₂]
    · exact ite_eq_left (hSC ⟨⟨x, h₂, rfl⟩, h₁⟩)

end Cutoff

section Supports
variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {ι : Type i} [LinearOrder ι]
    {D : IndexTwo H} (C : IndexTwo.TerminalData D ι)
    (A : SmoothRep.{0,g,max g v} ℂ G) (s : Finset ι)
    {Q : Subgroup H} {V : Type r} [AddCommGroup V] [Module ℂ V]
    {σ : Representation ℂ Q V}
    (q : (SmoothRep.restrictSubgroup H A).representation.Equiv (smoothInduced Q σ))

/-- Right parabolic stability in the form needed for support subspaces. -/
def Stable (P : Subgroup H) (X : Set (LeftQuotient Q)) : Prop :=
  ∀ p : P, ∀ x, quotientMap Q (x * p.val) ∈ X → quotientMap Q x ∈ X

/-- Sections supported on a given right-stable set of left cosets, transported
back to the original representation. -/
def space (X : Set (LeftQuotient Q)) (h : Stable (C.P s) X) :
    Subrepresentation (source C A s).ρ where
  toSubmodule := {
    carrier := {f | ∀ x, quotientMap Q x ∉ X → eval Q σ (q f) x = 0}
    zero_mem' := by
      intro x _
      rw [map_zero]
      rfl
    add_mem' := by
      intro f k hf hk x hx
      rw [map_add]
      change eval Q σ (q f) x + eval Q σ (q k) x = 0
      rw [hf x hx, hk x hx, add_zero]
    smul_mem' := by
      intro c f hf x hx
      rw [map_smul]
      change c • eval Q σ (q f) x = 0
      rw [hf x hx, smul_zero] }
  apply_mem_toSubmodule p f hf x hx := by
    change eval Q σ (q.toIntertwiningMap
      ((SmoothRep.restrictSubgroup H A).representation p.val f)) x = 0
    rw [Representation.IntertwiningMap.isIntertwining _ _ q.toIntertwiningMap p.val f]
    exact hf (x * p.val) (fun hy => hx (h p x hy))

variable {n : ℕ} (X : Fin (n + 1) → Set (LeftQuotient Q))
    (hX : ∀ j, Stable (C.P s) (X j)) (hm : Monotone X)
    (hz : X 0 = ∅) (he : X (Fin.last n) = Set.univ)

/-- The actual support filtration of the parabolic restriction. -/
def flag : ObjectRepFiltration (source C A s) n :=
  ObjectRepFiltration.ofSubrepresentations (fun j => space C A s q (X j) (hX j))
    (fun _ _ hij _ hf x hx => hf x (fun h' => hx (hm hij h')))
    (by
      apply Subrepresentation.toSubmodule_injective
      apply le_antisymm _ bot_le
      intro f hf
      apply (Submodule.mem_bot ℂ).mpr
      apply q.toLinearEquiv.injective
      change q f = q 0
      rw [map_zero]
      exact Subtype.ext (Subtype.ext (funext fun x => hf x (by rw [hz]; simp))))
    (by
      apply Subrepresentation.toSubmodule_injective
      apply le_antisymm le_top
      intro f _ x hx
      exact (hx (he.symm ▸ Set.mem_univ _)).elim)

variable (θ : H → H)
    (hq : ∀ f x, eval Q σ (q f) (θ x) = 0 → eval Q σ (q (A.representation D.ε f)) x = 0)

/-- Transport of support under precomposition by the indicated group map. -/
def Moves (θ : H → H) (Y Z : Set (LeftQuotient Q)) : Prop :=
  ∀ x, quotientMap Q (θ x) ∈ Y → quotientMap Q x ∈ Z

include hq in
theorem moves_space {Y Z : Set (LeftQuotient Q)} (hY : Stable (C.P s) Y)
    (hZ : Stable (C.P s) Z) (h : Moves θ Y Z) (f) (hf : f ∈ space C A s q Y hY) :
    A.representation D.ε f ∈ space C A s q Z hZ :=
  fun x hx => hq f x (hf (θ x) (fun hy => hx (h x hy)))

variable (hθ : ∀ j, Moves θ (X j) (X j))

include hq hθ in
theorem preserves_flag (j) (f) (hf : f ∈ (flag C A s q X hX hm hz he).subrepresentation j) :
    A.representation D.ε f ∈ (flag C A s q X hX hm hz he).subrepresentation j :=
  moves_space C A s q θ hq (hX j) (hX j) (hθ j) f hf

/-- A paired step is covered by two exchanged open sets which meet in
precisely the preceding open set. -/
def PairedOpen (P : Subgroup H) (θ : H → H) (L U : Set (LeftQuotient Q)) : Prop :=
  ∃ Y Z : Set (LeftQuotient Q), Stable P Y ∧ Stable P Z ∧ IsOpen Y ∧ IsOpen Z ∧
    Y ∩ Z = L ∧ Y ∪ Z = U ∧ Moves θ Y Z ∧ Moves θ Z Y

variable [CompactSpace (LeftQuotient Q)] (hQ : IsClosed (Q : Set H))

include hq hQ in
theorem pair_of_open (j : Fin n)
    (h : PairedOpen (C.P s) θ (X j.castSucc) (X j.succ)) :
    Pair C A s (flag C A s q X hX hm hz he) j := by
  obtain ⟨Y, Z, hY, hZ, hy, hu, hl, hh, hyz, hzy⟩ := h
  refine ⟨space C A s q Y hY, space C A s q Z hZ, ?_, ?_,
    moves_space C A s q θ hq hY hZ hyz, moves_space C A s q θ hq hZ hY hzy⟩
  · apply le_antisymm
    · rintro f ⟨hf, hk⟩ x hx
      rw [← hl] at hx
      by_cases h : quotientMap Q x ∈ Y
      · exact hk x (fun h' => hx ⟨h, h'⟩)
      · exact hf x h
    · intro f hf
      exact ⟨fun x hx => hf x (fun h => hx (show quotientMap Q x ∈ Y ∩ Z from hl.symm ▸ h).1),
        fun x hx => hf x (fun h => hx (show quotientMap Q x ∈ Y ∩ Z from hl.symm ▸ h).2)⟩
  · apply le_antisymm
    · intro f hf x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
      rw [← hh] at hx
      change eval Q σ (q (a + b)) x = 0
      rw [map_add]
      change eval Q σ (q a) x + eval Q σ (q b) x = 0
      rw [ha x (fun h => hx (Or.inl h)), hb x (fun h => hx (Or.inr h)), add_zero]
    · intro f hf
      obtain ⟨k, hk, hk'⟩ := split_section Q hQ σ hy hu (q f) (fun x hx =>
        hf x (fun h => hx (hh.symm ▸ h)))
      refine Submodule.mem_sup.mpr ⟨q.symm k, ?_, f - q.symm k, ?_, add_sub_cancel _ _⟩
      · intro x hx
        change eval Q σ (q (q.symm k)) x = 0
        rw [Representation.Equiv.apply_symm_apply]
        exact hk x hx
      · intro x hx
        change eval Q σ (q (f - q.symm k)) x = 0
        rw [map_sub, Representation.Equiv.apply_symm_apply]
        change eval Q σ (q f) x - eval Q σ k x = 0
        rw [hk' x hx, sub_self]

include hQ in
/-- Supply the support data at an actual induced representation from opens
in its left quotient. The remaining identifications concern only fixed grades. -/
theorem models_of_opens (hs : s.map C.action.a.toEmbedding = s)
    {α : Type w} (F : α → Piece.{g,u} H) (c : α ↪ Fin n)
    (fixed : ∀ a, Fixed C A s (flag C A s q X hX hm hz he) hs
      (preserves_flag C A s q X hX hm hz he θ hq hθ) (c a) (F a))
    (ex : ∀ j ∉ Set.range c, PairedOpen (C.P s) θ (X j.castSucc) (X j.succ)) :
    Models C A s hs F := by
  exact ⟨n, flag C A s q X hX hm hz he, preserves_flag C A s q X hX hm hz he θ hq hθ,
    c, fixed, fun j hj => pair_of_open C A s q X hX hm hz he θ hq hQ j (ex j hj)⟩

end Supports
end Langlands.Endoscopy.CoTempered.ComponentEuler.Support
