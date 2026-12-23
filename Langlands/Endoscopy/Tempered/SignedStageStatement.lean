import Langlands.Endoscopy.Tempered.SelectedFiniteStatement
import Langlands.Endoscopy.Tempered.SignedPlaceActionStatement
import Langlands.Endoscopy.Tempered.OuterSupportStatement
import Langlands.Endoscopy.Tempered.InducedStageStatement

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

/-- Restricted simultaneous comparison on the exterior component, with
localization at the distinguished and auxiliary places and separating
Levi traces. The summed identity uses the restricted comparison input. -/
structure ExteriorRows (restricted : Prop) where
  X : Type x
  [finite : Fintype X]
  N : Lifts.{x,c} X
  F : Type f
  D : Family.{x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} N F
  i₀ : X
  inputs : D.Inputs
  summed : restricted → D.comparison.Summed
  distinguished : ∃ e σ, P.FullSourceAt D.distinguished i₀ e σ ∧
    P.FullTargetAt D.distinguished i₀ e σ
  auxiliary : ∀ v, OuterAuxiliary.{u,v,w,i,g,r,o,a,j,y₂,u₂,l,q,x,c,G,V,Y,k} (D.aux v) i₀
  levi : LeviTests.{x,α₂,β₂,γ₂} X
  [points : ∀ v, Nonempty (levi.Y v)]
  Λ : Type δ₂
  [monoid : Monoid Λ]
  coord : X → (Λ →* ℂ)
  injective : Function.Injective coord
  covers : levi.Covers coord
  independent : ∀ v, LinearIndependent ℂ (levi.trace v)
  realizes : D.comparison.RealizesLevi levi

/-- Connected geometry and finite selection before the Jacquet equation
has been evaluated on the ambient induction. -/
structure SelectedSource.Geometry {P : TablePlace.{u,v,w,i,g,r,o,a}}
    [LocallyCompactSpace P.H] [NonarchimedeanGroup P.H]
    (S : P.SelectedSource.{u,v,w,i,g,r,o,a,j',v',t'}) : Prop where
  closed : IsClosed (S.par.P : Set P.H)
  unipotent : IsClosed (S.U : Set P.H)
  compact : ∃ K : Set P.H, IsCompact K ∧ ∀ x : P.H,
    ∃ p : S.par.P, ∃ y ∈ K, (p : P.H) * y = x
  limit : Jacquet.Localization.IsLimitOfCompactSubgroups S.U
  kernel : IsOpen (S.χ.ker : Set S.U)
  geometry : HeredityGeometry S.par.P S.U S.par.split.projection S.par.half S.χ S.M S.ξ
  smooth : ∀ d, IsSmooth ((S.ρ.rep d).comp S.par.split.projection)
  multiplicity : ∀ d, Nontrivial (functionals S.M S.ξ (S.ρ.rep d)) →
    Module.finrank ℂ (functionals S.M S.ξ (S.ρ.rep d)) = 1
  strong : SmoothStrong S.M S.ξ S.ρ.rep S.labels
  fixed : ∀ d, Nontrivial (functionals S.M S.ξ (S.ρ.rep d)) →
    Nonempty ((S.lift.act (S.ρ.rep d)).Equiv (S.ρ.rep d))
  selection : FiniteLocal.Selection.{u,v,w,i,g,r,o,a,j,l,q,j',max g v'} P S.Y S.T

/-- Inputs for one word. Only the residual claims are passed to the signed
inducing data. The two alternatives concern different test spaces. -/
def SignedRows (restricted : Prop) : Prop :=
  ∀ [NonarchimedeanGroup (P.B.group P.x).X] [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure]
    [NonarchimedeanGroup P.H],
    P.B.Paired P.p.residual → (P.B.packet P.p.residual).MultiplicityFree →
    (∀ b : Key P.K, b.G = P.p.residual.G → b.G.Smaller P.x.G → b.G.Tempered b.ψ → P.D.ECR2 b) →
    ∃ D : P.SignedSource.{u,v,w,i,g,r,o,a,j₂,t₂,q₂,f₂,k₂},
      (∃ (Y₀ : P.SelectedSource.{u,v,w,i,g,r,o,a,j',v',t'})
         (X : P.SelectedTarget.{u,v,w,i,g,r,o,a,h₁,j₁,b₁,z₁,e₁,p₁,t₁}),
        (∀ d, IsAdmissible (Y₀.Y d)) ∧ D.Ordinary Y₀.N Y₀.η ∧
        Y₀.Geometry.{u,v,w,i,g,r,o,a,j,l,q,j',v',t'} ∧
        SelectedTest.{u,v,w,i,g,r,o,a,j',v',k',s',t',h₁,j₁,b₁,z₁,e₁,p₁,o₁,k₁,l₁,t₁} Y₀ X ∧
        Nonempty (X.FiniteRows.{u,v,w,i,g,r,o,a,j,l,q,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,I,S,L,J,U,K,B,O,α,β,γ,δ,ε,η,uSg,uHg,uSv,uHv,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux,j₁,b₁,h₁,z₁,e₁,p₁,t₁})) ∨
      (D.Exterior ∧ Nonempty (P.ExteriorRows.{u,v,w,i,g,r,o,a,j,l,q,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,y₂,u₂,α₂,β₂,γ₂,δ₂} restricted))

end TablePlace

namespace InducedLabels
variable {W₀ : Type u} [Group W₀] [TopologicalSpace W₀]
    (L₀ : LocalSystem.{u,v,w,i,g,r,o,a} W₀) (G₀ : Index (Quadratic W₀)) (φ : G₀.Param)
    (q₀ : (L₀.table G₀.extension).Presentation (G₀.key φ))

/-- Evaluate the word on the fixed local system and its original transfers. -/
def wordPlace (z : q₀.Word)
    (τ : residualGroup (L₀.table G₀.extension) (G₀.key φ) ≃ₜ*
      residualGroup (L₀.table G₀.extension) (G₀.key φ)) : TablePlace.{u,v,w,i,g,r,o,a} where
  W := W₀
  K := G₀.extension
  B := L₀.table G₀.extension
  D := L₀.transfer G₀.extension
  R := L₀.ops G₀.extension
  x := G₀.key φ
  p := q₀
  z := z
  c := τ

end InducedLabels

/-- The proper tempered step on the local system from the two signed
comparisons for words with trivial permutation. -/
def SignedStageStatement : Prop :=
  ∀ {W₀ : Type u} [Group W₀] [TopologicalSpace W₀]
    (L₀ : LocalSystem.{u,v,w,i,g,r,o,a} W₀) (C : Comparisons W₀)
    (G₀ : Index (Quadratic W₀)) (φ : G₀.Param),
    (L₀.claims C).Below G₀ → C.restricted G₀ → G₀.Tempered φ →
    ∀ (q₀ : (L₀.table G₀.extension).Presentation (G₀.key φ))
      (A : Presentations (L₀.ops G₀.extension) q₀),
      InductionInput (L₀.ops G₀.extension) q₀ A →
      (∀ z : q₀.Word, z.perm = 1 → ∃ τ,
        (wordPlace L₀ G₀ φ q₀ z τ).SignedRows.{u,v,w,i,g,r,o,a,j,l,q,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,I,S,L,J,U,K,B,O,α,β,γ,δ,ε,η,uSg,uHg,uSv,uHv,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux,j',v',t',k',s',j₁,b₁,h₁,z₁,e₁,p₁,t₁,o₁,k₁,l₁,j₂,t₂,q₂,f₂,k₂,y₂,u₂,α₂,β₂,γ₂,δ₂} (C.restricted G₀)) →
        L₀.Relations G₀ φ ∧ ((L₀.table G₀.extension).packet (G₀.key φ)).MultiplicityFree ∧
        (L₀.table G₀.extension).TemperedMembers (G₀.key φ) ∧
        (L₀.ops G₀.extension).Realizes q₀ (A.counts q₀)

end Langlands.Endoscopy.Tempered
