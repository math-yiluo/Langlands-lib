import Langlands.Endoscopy.CoTempered.InitialComponentDegrees

/-! # Product coordinates for the surviving faces of the signed complex -/

namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.Twisted InitialProduct Jacquet.Localization
open _root_.CategoryTheory
universe g r
set_option maxHeartbeats 1400000

namespace InitialComponentFaces
variable {G : Type g} [Group G] [TopologicalSpace G]
    {L H : LocalGroup.{g}} [LocallyCompactSpace L.identity.toSubgroup]
    [NonarchimedeanGroup L.identity.toSubgroup] [LocallyCompactSpace H.identity.toSubgroup]
    [NonarchimedeanGroup H.identity.toSubgroup]
    {D : IndexTwo L.identity.toSubgroup} {E : IndexTwo H.identity.toSubgroup}
    {ι κ : Type g} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
    (C : D.TerminalData ι) (R : E.TerminalData κ)
    (e : L.X ≃ₜ* (G × H.X)) (j : κ ↪ ι)

/-- Matching on the identity subgroups, the outside representatives and the
parabolics and radicals indexed by embedded sets of removed roots. -/
structure Shape : Prop where
  component : ∀ x, x ∈ L.identity.toSubgroup ↔ (e x).2 ∈ H.identity.toSubgroup
  outside : (e D.ε).2 = E.ε
  roots : ∀ i, j (R.action.a i) = C.action.a (j i)
  compact : ∀ s, CompactSpace (Induction.LeftQuotient (R.P s))
  parabolic : ∀ s (x : L.identity.toSubgroup), x ∈ C.P (s.map j) ↔
    (⟨(e x).2,(component x).mp x.property⟩ : H.identity.toSubgroup) ∈ R.P s
  radical : ∀ s (x : L.identity.toSubgroup), x ∈ C.U (s.map j) ↔ (e x).1 = 1 ∧
    (⟨(e x).2,(component x).mp x.property⟩ : H.identity.toSubgroup) ∈ R.U s

/-- Every other radical contains a first-factor subgroup with vanishing
coinvariants on the chosen representation. -/
def Off (A : SmoothRep.{0,g,max g r} ℂ G) : Prop :=
  ∀ u, (¬ ∃ s : Finset κ, s.map j = u) → ∃ W : Subgroup G,
    Subsingleton (Coinvariants A.representation W 1) ∧
      ∀ w : W, ∃ x : L.identity.toSubgroup, x ∈ C.U u ∧ e x = ((w : G),1)
end InitialComponentFaces
open InitialComponentFaces

/-- Product comparison of all signed degrees from the radical and parabolic
conditions, without an order requirement on the root embedding. -/
def InitialComponentFacesStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {L H : LocalGroup.{g}} [LocallyCompactSpace L.identity.toSubgroup]
    [NonarchimedeanGroup L.identity.toSubgroup] [LocallyCompactSpace H.identity.toSubgroup]
    [NonarchimedeanGroup H.identity.toSubgroup]
    {D : IndexTwo L.identity.toSubgroup} {E : IndexTwo H.identity.toSubgroup}
    {ι κ : Type g} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
    (C : D.TerminalData ι) (R : E.TerminalData κ)
    (π : L.Irr.{g,max g r}) (τ : H.Irr.{g,max g r})
    (e : L.X ≃ₜ* (G × H.X)) (A : SmoothRep.{0,g,max g r} ℂ G) (j : κ ↪ ι),
    Shape C R e j → Off.{g,r} C e j A → (tensor e A (H.model τ) ≅ L.model π) →
    ∀ k, Nonempty (InitialComponent.term.{g,g,r} C π k ≅ tensor e A (InitialComponent.term.{g,g,r} R τ k))

end Langlands.Endoscopy.CoTempered
