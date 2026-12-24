import Langlands.Endoscopy.Tempered.SignedStageStatement
import Langlands.Endoscopy.Tempered.ExteriorCellStatement

/-! # The proper tempered step allowing full Whittaker spaces -/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Simultaneous Whittaker Generic GenericIntertwining
open MeasureTheory InducedLabels

universe u v w i g r o a j l q x c G V f h s b W Y k R d m n I S L J U K B O α β γ δ ε η
universe uSg uHg uSv uHv uFam uGrp uLeft uRight uBasis uReg uAux
universe j' v' t' k' s' j₁ b₁ h₁ z₁ e₁ p₁ t₁ o₁ k₁ l₁
universe j₂ t₂ q₂ f₂ k₂ y₂ u₂ α₂ β₂ γ₂ δ₂

namespace TablePlace
variable (P : TablePlace.{u,v,w,i,g,r,o,a})

/-- The ordinary and exterior comparisons may each use the equations on the
whole Whittaker space of the inducing representation. -/
def CommonRows (restricted : Prop) : Prop :=
  ∀ [NonarchimedeanGroup (P.B.group P.x).X] [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure]
    [NonarchimedeanGroup P.H],
    P.B.Paired P.p.residual → (P.B.packet P.p.residual).MultiplicityFree →
    (∀ b : Key P.K, b.G = P.p.residual.G → b.G.Smaller P.x.G → b.G.Tempered b.ψ → P.D.ECR2 b) →
    ∃ D : P.SignedSource.{u,v,w,i,g,r,o,a,j₂,t₂,q₂,f₂,k₂},
      (∃ (Y₀ : P.SelectedSource.{u,v,w,i,g,r,o,a,j',v',t'})
         (X : P.SelectedTarget.{u,v,w,i,g,r,o,a,h₁,j₁,b₁,z₁,e₁,p₁,t₁}),
        (∀ d, IsAdmissible (Y₀.Y d)) ∧ (D.Ordinary Y₀.N Y₀.η ∨ D.CommonCell Y₀.N Y₀.η) ∧
        Y₀.Geometry.{u,v,w,i,g,r,o,a,j,l,q,j',v',t'} ∧
        SelectedTest.{u,v,w,i,g,r,o,a,j',v',k',s',t',h₁,j₁,b₁,z₁,e₁,p₁,o₁,k₁,l₁,t₁} Y₀ X ∧
        Nonempty (X.FiniteRows.{u,v,w,i,g,r,o,a,j,l,q,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,I,S,L,J,U,K,B,O,α,β,γ,δ,ε,η,uSg,uHg,uSv,uHv,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux,j₁,b₁,h₁,z₁,e₁,p₁,t₁})) ∨
      ((D.Exterior ∨ D.ExteriorCell) ∧ Nonempty (P.ExteriorRows.{u,v,w,i,g,r,o,a,j,l,q,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,y₂,u₂,α₂,β₂,γ₂,δ₂} restricted))

end TablePlace

/-- Proper tempered induction allowing the two common-cell calculations. -/
def CommonStageStatement : Prop :=
  ∀ {W₀ : Type u} [Group W₀] [TopologicalSpace W₀]
    (L₀ : LocalSystem.{u,v,w,i,g,r,o,a} W₀) (C : Comparisons W₀)
    (G₀ : Index (Quadratic W₀)) (φ : G₀.Param),
    (L₀.claims C).Below G₀ → C.restricted G₀ → G₀.Tempered φ →
    ∀ (q₀ : (L₀.table G₀.extension).Presentation (G₀.key φ))
      (A : Presentations (L₀.ops G₀.extension) q₀),
      InductionInput (L₀.ops G₀.extension) q₀ A →
      (∀ z : q₀.Word, z.perm = 1 → ∃ τ,
        (wordPlace L₀ G₀ φ q₀ z τ).CommonRows.{u,v,w,i,g,r,o,a,j,l,q,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,I,S,L,J,U,K,B,O,α,β,γ,δ,ε,η,uSg,uHg,uSv,uHv,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux,j',v',t',k',s',j₁,b₁,h₁,z₁,e₁,p₁,t₁,o₁,k₁,l₁,j₂,t₂,q₂,f₂,k₂,y₂,u₂,α₂,β₂,γ₂,δ₂} (C.restricted G₀)) →
        L₀.Relations G₀ φ ∧ ((L₀.table G₀.extension).packet (G₀.key φ)).MultiplicityFree ∧
        (L₀.table G₀.extension).TemperedMembers (G₀.key φ) ∧
        (L₀.ops G₀.extension).Realizes q₀ (A.counts q₀)

end Langlands.Endoscopy.Tempered
