import Langlands.Endoscopy.Tempered.LocalizedWeakStatement

/-! # The localized operator on a transported sum of restricted inductions -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Simultaneous HarmonicAnalysis MeasureTheory

universe u v w i g r o a x c G V f h

namespace TablePlace
variable (P : TablePlace.{u,v,w,i,g,r,o,a}) {F : Type f} {S : Space.{G,f} F}

/-- Transport of the actual representation and paired operator, with the action
of a test integrated against every algebraic matrix coefficient. -/
def OnOccurrences (e : S.G ≃ₜ* P.H) (M : Model.{G,V,f} S) : Prop :=
  (∃ t : M.V ≃ₗ[ℂ] (∀ j, P.occurrenceSpace j),
    (∀ y v j, t (M.π y v) j = restrictedInd P.R P.p j (e y) (t v j)) ∧
    (∀ v j, t (M.R v) j = (↑(P.B.C.kind (P.B.P P.x).group).index : ℂ)⁻¹ •
      occurrenceMap P.R P.p P.z j (t v j))) ∧
  ∀ f v (ℓ : M.V →ₗ[ℂ] ℂ), ℓ (M.action f v) = ∫ y, S.eval f y * ℓ (M.π y v) ∂S.μ

end TablePlace

/-- Existence for smooth tests and identification of a given localized operator
under transport. The matching assertion also requires the ordered tensor formula. -/
def TransportedActionStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) {F : Type f},
    (∀ (S : Space.{G,f} F) (e : S.G ≃ₜ* P.H), Measure.map e S.μ = P.haar →
      (∀ f, ∃ h : SchwartzBruhat P.H, ∀ y, S.eval f y = h (e y)) →
      ∃ M : Model.{G,max g r o,f} S, P.OnOccurrences e M) ∧
    ∀ {X : Type x} {N : Lifts.{x,c} X} (D : Place.{x,c,G,V,f,h} N F) (k : X)
      (e : D.space.G ≃ₜ* P.H), Measure.map e D.space.μ = P.haar →
      P.OnOccurrences e (TablePlace.localModel D k) →
    ∀ φ : SchwartzBruhat P.H → F, (∀ f y, D.space.eval (φ f) y = outerAverage P.c f (e y)) →
      P.BlocksAt D k φ ∧
      ∀ ψ : P.pair.Tests → (D.target k).Y,
        (∀ h, (D.target k).value (ψ h) =
          P.B.S.connectedValue P.pair.split.pos.param P.pair.posPacket h.1 *
          P.B.S.connectedValue P.pair.split.neg.param P.pair.negPacket h.2) →
        (∀ f h, P.pair.Matches (P.extend f) h → (D.target k).Matches (φ f) (ψ h)) →
        P.MatchedAt.{u,v,w,i,g,r,o,a,x,c,G,V,f,h,max o r,max o r} D k

end Langlands.Endoscopy.Tempered
