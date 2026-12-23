import Langlands.Endoscopy.CoTempered.ComponentCoinvariants
import Langlands.Endoscopy.CoTempered.ComponentOrbit
import Langlands.Representation.Induction.Equivalences

/-! # The fixed orbit criterion for the component trace -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.Support
open Langlands.Aubert.Twisted Induction Geometric Saturation
open Jacquet.Localization (IsLimitOfCompactSubgroups)
universe g i v r u w

variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G}
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {ι : Type i} [LinearOrder ι]
    {D : IndexTwo H} (C : IndexTwo.TerminalData D ι)
    (A : Langlands.SmoothRep.{0,g,max g v} ℂ G) (s : Finset ι) (hs : s.map C.action.a.toEmbedding = s)
    {n : ℕ} (hU : IsLimitOfCompactSubgroups (C.U s))

section General
variable (t : ObjectRepFiltration (source C A s) n) (j : Fin n)
    (ht : ∀ j x, x ∈ t.subrepresentation j → A.representation D.ε x ∈ t.subrepresentation j)
    (Y : Rep.{r} ℂ (C.P s))
    (p : (t.subrepresentation j.succ).toRepresentation.IntertwiningMap Y.ρ)
    (hp : Function.Surjective p)
    (hk : ∀ f : t.subrepresentation j.succ, p f = 0 ↔ f.val ∈ t.subrepresentation j.castSucc)

/-- Test the model after smooth induction of the coinvariants using only
representatives in the original support grade. -/
def Matches (B : Module.End ℂ Y) (F : Piece.{g,u} H) : Prop :=
  ∃ e : (smoothInduced (C.P s) (coinvariants C s Y).ρ).Equiv F.obj.ρ,
    ∀ f k, (∀ x, ∃ y : Y, eval (C.P s) _ f (C.action.θ.symm x) = quotient C s Y y ∧
      eval (C.P s) _ k x = quotient C s Y (B y)) → e k = F.op (e f)

include hU hp hk in
/-- Applying the model criterion to the actual image filtration. -/
theorem fixed_of_matches (B : Module.End ℂ Y)
    (hB : ∀ f, B (p f) = p (t.stepEndomorphism (A.representation D.ε) ht j.succ f))
    (F : Piece.{g,u} H) (m : Matches C s Y B F) : Fixed C A s t hs ht j F := by
  obtain ⟨e, he⟩ := m
  let b := compareGrade C A s t j hU Y p hp hk
  refine ⟨(smoothInducedEquiv (C.P s) b).trans e, fun f k h => ?_⟩
  apply he (smoothInducedEquiv (C.P s) b f) (smoothInducedEquiv (C.P s) b k)
  intro x
  obtain ⟨v, hv⟩ := gradeClass_surjective C A s t j (eval (C.P s) _ f (C.action.θ.symm x))
  refine ⟨p v, ?_, ?_⟩
  · rw [smoothInducedEquiv_eval, ← hv]
    exact compareGrade_class C A s t j hU Y p hp hk v
  · rw [smoothInducedEquiv_eval, h, ← hv, hB]
    exact compareGrade_action C A s t j hU Y p hp hk hs ht v

end General

section Orbits
variable {Q : Subgroup H} (σ : Induction.SmoothRep.{0,g,r} ℂ Q)
    (q : (Langlands.SmoothRep.restrictSubgroup H A).representation.Equiv (smoothInduced Q σ.obj.ρ))
    (B : Module.End ℂ σ.obj)
    (hB : ∀ f x, eval Q σ.obj.ρ (q (A.representation D.ε f)) x =
      B (eval Q σ.obj.ρ (q f) (C.action.θ x)))
    (hQ : ∀ x, C.action.θ x ∈ Q ↔ x ∈ Q)
    (d : OrderedDoubleCosets Q (C.P s) n) (j : Fin n)

local notation "O" => orbitRep C s σ d j

/-- The remaining local comparison takes place on a compactly induced
representation of the target parabolic. The two correction factors can be
chosen for each fixed coset separately. -/
def OrbitMatch (F : Piece.{g,u} H) : Prop :=
  ∃ (y : Q) (a : C.P s), C.action.θ ((d.representative j)⁻¹) =
    y.val * ((d.representative j)⁻¹ * a.val) ∧
    ∀ T : Module.End ℂ (O),
      (∀ (k : O) (b : C.P s), eval _ _ (T k).val b = B (σ.obj.ρ y
        (eval _ _ k.val (a * ⟨C.action.θ b.val, (C.action.parabolic_of_eq hs _).mp b.property⟩)))) →
      Matches C s (O) T F

variable [CompactSpace (LeftQuotient Q)] [SigmaCompactSpace H] [T2Space H]
    (hcQ : IsClosed (Q : Set H)) (hcP : IsClosed (C.P s : Set H))

include hB in
omit [CompactSpace (LeftQuotient Q)] [SigmaCompactSpace H] [T2Space H] in
private theorem vanishing (f) (x) (h : eval Q σ.obj.ρ (q f) (C.action.θ x) = 0) :
    eval Q σ.obj.ρ (q (A.representation D.ε f)) x = 0 := by
  exact (hB f x).trans ((congrArg B h).trans (map_zero B))

local notation "t" => orderedFlag C A s hs q hQ d
local notation "hq" => vanishing C A σ q B hB
local notation "ht" => preserves_ordered C A s hs q hq hQ d

include hU hcQ hcP in
theorem fixed_of_orbitMatch (hj : IsFixed d C.action.θ j)
    (F : Piece.{g,u} H) (m : OrbitMatch C s hs σ B d j F) : Fixed C A s t hs ht j F := by
  obtain ⟨y, a, ha, h⟩ := m
  exact fixed_of_matches C A s hs hU t j ht (O)
    (restrict C A s hs σ q hQ d j hj hcQ hcP)
    (restrict_surjective C A s hs σ q hQ d j hj hcQ hcP)
    (restrict_kernel C A s hs σ q hQ d j hj hcQ hcP)
    (orbitOperator C A s hs σ q hq hQ d j hj hcQ hcP)
    (orbitOperator_restrict C A s hs σ q hq hQ d j hj hcQ hcP) F
    (h _ (orbitOperator_eval C A s hs σ q hq hQ d j hj hcQ hcP B hB y a ha))

include hU hcQ hcP hB hQ in
/-- All support spaces, exchanged steps, Jacquet maps and the action on
fixed grades are supplied by the ordered double-coset construction. -/
theorem models_of_orbitMatches {α : Type w} (F : α → Piece.{g,u} H) (c : α ↪ Fin n)
    (index : ∀ j, IsFixed d C.action.θ j ↔ j ∈ Set.range c)
    (m : ∀ a, OrbitMatch C s hs σ B d (c a) (F a)) : Models C A s hs F :=
  models_of_order C A s hs q hq hQ d hcQ F c (fun j => (index j).mp)
    (fun a => fixed_of_orbitMatch C A s hs hU σ q B hB hQ d (c a) hcQ hcP
      ((index _).mpr ⟨a,rfl⟩) (F a) (m a))

end Orbits

open Langlands.Endoscopy.Classification Langlands.Group.RelativeWeylIndexing Classical
universe l

/-- A common inducing realization and orbit comparisons indexed by folded
minimal representatives suffice for the entire stable-term hypothesis. -/
theorem filteredTerms_of_orbitMatches {L : LocalGroup.{g}}
    [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
    [SigmaCompactSpace L.identity.toSubgroup]
    {D : IndexTwo L.identity.toSubgroup} {ι : Type i} [Fintype ι] [LinearOrder ι]
    (C : IndexTwo.TerminalData D ι) {J : Type l} [Fintype J]
    (e : J ≃ {i // i ≤ C.action.a i}) (p : Finset ι)
    {W : Type w} [Group W] [Fintype W] {N : CoxeterMatrix J} (cs : CoxeterSystem N W)
    (A : Langlands.SmoothRep.{0,g,max g v} ℂ L.X)
    {Q : Subgroup L.identity.toSubgroup} [CompactSpace (LeftQuotient Q)]
    (σ : Induction.SmoothRep.{0,g,r} ℂ Q)
    (q : (Langlands.SmoothRep.restrictSubgroup L.identity.toSubgroup A).representation.Equiv
      (smoothInduced Q σ.obj.ρ)) (B : Module.End ℂ σ.obj)
    (hB : ∀ f x, eval Q σ.obj.ρ (q (A.representation D.ε f)) x =
      B (eval Q σ.obj.ρ (q f) (C.action.θ x)))
    (hQ : ∀ x, C.action.θ x ∈ Q ↔ x ∈ Q) (hcQ : IsClosed (Q : Set L.identity.toSubgroup))
    (hcP : ∀ s, IsClosed (C.P s : Set L.identity.toSubgroup))
    (hU : ∀ s, IsLimitOfCompactSubgroups (C.U s))
    (F : W → Finset J → Piece.{g,u} L.identity.toSubgroup)
    (h : ∀ s hs, ∃ (n : ℕ) (d : OrderedDoubleCosets Q (C.P s) n)
      (c : ↥(minimalReps cs (retained e p) (retained e s)) ↪ Fin n),
      (∀ j, IsFixed d C.action.θ j ↔ j ∈ Set.range c) ∧
      ∀ a, OrbitMatch C s hs σ B d (c a)
        (F a.val (simpleImage cs a.val (retained e s) ∩ retained e p))) :
    FilteredTerms C e p cs A F := by
  apply filteredTerms_of_support C e p cs A F hcP hU
  intro s hs
  obtain ⟨n, d, c, index, m⟩ := h s hs
  exact models_of_orbitMatches C A s hs (hU s) σ q B hB hQ d hcQ (hcP s) _ c index m

end Langlands.Endoscopy.CoTempered.ComponentEuler.Support
