import Langlands.Endoscopy.CoTempered.InitialComponentTensor
import Langlands.Endoscopy.CoTempered.ComponentExtensionTerms

/-! # Assembling signed degrees from the surviving terms -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.Twisted Aubert.General InitialProduct
open scoped TensorProduct
open _root_.CategoryTheory
universe g r
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency.types false

namespace InitialComponentDegrees
variable {L : LocalGroup.{g}} [LocallyCompactSpace L.identity.toSubgroup]
    [NonarchimedeanGroup L.identity.toSubgroup] {D : IndexTwo L.identity.toSubgroup}
    {ι : Type g} [Fintype ι] [LinearOrder ι] (C : D.TerminalData ι)
    (π : L.Irr.{g,max g r})

local notation "A₀" => SmoothRep.restrictSubgroup L.identity.toSubgroup (L.model π)

/-- The connected normalized induction–Jacquet term at a set of removed roots. -/
abbrev part (s : Finset ι) := Complex.termObject.{g,g,r} C.P C.M C.U C.dec C.closed (A₀) s

/-- Unsigned transport of one term by the outside element. -/
abbrev move {s t : Finset ι} (h : s.map C.action.a.toEmbedding = t) :
    part.{g,r} C π s →ₗ[ℂ] part.{g,r} C π t :=
  termTransport C.dec C.closed C.action (A₀) (A₀) ((L.model π).representation D.ε)
    (C.component.{g,g,r} (L.model π)) h
end InitialComponentDegrees
open InitialComponentDegrees

/-- Vanishing off the embedded faces and compatible connected comparisons
on those faces imply factorization for each signed homogeneous degree. -/
def InitialComponentDegreesStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G]
    {L H : LocalGroup.{g}} [LocallyCompactSpace L.identity.toSubgroup]
    [NonarchimedeanGroup L.identity.toSubgroup] [LocallyCompactSpace H.identity.toSubgroup]
    [NonarchimedeanGroup H.identity.toSubgroup]
    {D : IndexTwo L.identity.toSubgroup} {E : IndexTwo H.identity.toSubgroup}
    {ι κ : Type g} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]
    (C : D.TerminalData ι) (R : E.TerminalData κ)
    (π : L.Irr.{g,max g r}) (τ : H.Irr.{g,max g r})
    (e : L.X ≃ₜ* (G × H.X)) (A : SmoothRep.{0,g,max g r} ℂ G) (j : κ ↪ ι)
    (h : ∀ x : L.identity.toSubgroup, (e x).2 ∈ H.identity.toSubgroup),
    (e D.ε).2 = E.ε → (∀ i, j (R.action.a i) = C.action.a (j i)) →
    (∀ u, (¬ ∃ s : Finset κ, s.map j = u) → Subsingleton (part.{g,r} C π u)) →
    ∀ f : ∀ s : Finset κ, (A ⊗[ℂ] part.{g,r} R τ s) ≃ₗ[ℂ] part.{g,r} C π (s.map j),
    (∀ s (x : L.identity.toSubgroup) (a : A) (b : part.{g,r} R τ s),
      f s (A.representation (e x).1 a ⊗ₜ[ℂ] (part.{g,r} R τ s).representation ⟨(e x).2,h x⟩ b) =
        (part.{g,r} C π (s.map j)).representation x (f s (a ⊗ₜ[ℂ] b))) →
    (∀ s t (hr : s.map R.action.a.toEmbedding = t)
      (hc : (s.map j).map C.action.a.toEmbedding = t.map j) (a : A) (b : part.{g,r} R τ s),
      f t (A.representation (e D.ε).1 a ⊗ₜ[ℂ] move.{g,r} R τ hr b) =
        move.{g,r} C π hc (f s (a ⊗ₜ[ℂ] b))) →
    ∀ k, Nonempty (InitialComponent.term.{g,g,r} C π k ≅ tensor e A (InitialComponent.term.{g,g,r} R τ k))

end Langlands.Endoscopy.CoTempered
