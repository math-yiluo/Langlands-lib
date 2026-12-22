import Langlands.Endoscopy.Tempered.OuterRemovalStatement
import Langlands.Endoscopy.Tempered.FullLocalizationStatement

/-! # The outer component in a restricted comparison -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Simultaneous Langlands.Endoscopy.Classification
universe u v w i g r o a j y t l q x c G V f h s b W Y k R d m n α β γ δ

/-- The auxiliary localization may use either the identity subgroup with
one or two pieces of the induction, or the full orthogonal group. -/
def OuterAuxiliary {X : Type x} {N : Lifts.{x,c} X} {F : Type f}
    (D : Place.{x,c,G,V,f,h} N F) (i₀ : X) : Prop :=
  ∃ Q : TablePlace.{u,v,w,i,g,r,o,a},
    (Q.LocalDetection.{u,v,w,i,g,r,o,a,j,y,t,l,q} ∧ ∃ φ, Q.BlocksAt D i₀ φ) ∨
    (Q.B.Presents Q.x ∧ Q.x.G.Tempered Q.x.ψ ∧ Q.OuterData ∧ ∃ e σ, Q.FullSourceAt D i₀ e σ)

/-- Isolate the designated summand of the restricted comparison and
normalize it on the nonidentity component. -/
def OuterSupportStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}), P.B.Presents P.x → P.x.G.Tempered P.x.ψ →
    P.OuterData →
    ∀ {X : Type x} [Fintype X] {N : Lifts.{x,c} X} {F : Type f}
      (D : Family.{x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} N F) (i₀ : X),
      D.Inputs → D.comparison.Summed →
      (∃ e σ, P.FullSourceAt D.distinguished i₀ e σ ∧ P.FullTargetAt D.distinguished i₀ e σ) →
      (∀ v, OuterAuxiliary.{u,v,w,i,g,r,o,a,j,y,t,l,q,x,c,G,V,Y,k} (D.aux v) i₀) →
      ∀ (L : LeviTests.{x,α,β,γ} X) [∀ v, Nonempty (L.Y v)]
        {Λ : Type δ} [Monoid Λ] (coord : X → (Λ →* ℂ)),
        Function.Injective coord → L.Covers coord →
        (∀ v, LinearIndependent ℂ (L.trace v)) → D.comparison.RealizesLevi L →
        InducedLabels.Supported P.R P.p P.z ∧
          ∀ t q, (D.distinguished.target i₀).Matches t q →
            (D.distinguished.target i₀).value q = (D.distinguished.pair i₀).op t

end Langlands.Endoscopy.Tempered
