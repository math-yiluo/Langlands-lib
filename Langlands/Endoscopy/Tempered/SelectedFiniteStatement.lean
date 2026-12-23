import Langlands.Endoscopy.Tempered.SelectedSupportStatement
import Langlands.Endoscopy.Tempered.FiniteWeakStatement

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Langlands.Endoscopy.Tempered
open Simultaneous WeakGlobalization NumberField Real.RestrictedTrace MeasureTheory HarmonicAnalysis
open Induction GenericIntertwining TablePlace

universe u v w i g r o a j l q x c G V f h s b W Y k R d m n I S L J U K B O α β γ δ ε η
universe uSg uHg uSv uHv uFam uGrp uLeft uRight uBasis uReg uAux
universe j' v' t' k' s' j₁ b₁ h₁ z₁ e₁ p₁ t₁ o₁ k₁ l₁

namespace TablePlace.SelectedTarget

/-- Standard and global rows for the weak comparison, including the
orbital matches of the two given charts at the distinguished place. -/
structure FiniteRows {P : TablePlace.{u,v,w,i,g,r,o,a}} [LocallyCompactSpace P.H]
    [P.haar.IsHaarMeasure] (X : P.SelectedTarget.{u,v,w,i,g,r,o,a,h₁,j₁,b₁,z₁,e₁,p₁,t₁}) where
  lift : (P.R.lift P.p P.z.toWeyl).rep ∈ P.H
  involutive : Function.Involutive P.c
  ι : Type I
  [finite : Fintype ι]
  L₀ : LocalData ι P.x.G.Weil
  R₀ : P.StandardRow L₀
  P₀ : Setting.{K,B}
  [compact : CompactSpace (Global.AdeleQuotient P₀.E)]
  A₀ : L₀.Simple P₀.C
  Hf : WeakGlobalization.Places.{I,K,B,u,O} P₀ A₀
  T₀ : Infinity P₀ A₀
  seed : P₀.seed = A₀.param
  rules : T₀.spectrum.ImageRules
  coordinates : ∀ p, P₀.InFamily p → Finite (Subgroup.center (P₀.centralizer p)) →
    Nonempty (T₀.spectrum.Coordinates p)
  A : L₀.signs.Presentation.{I,x}
  M : L₀.signs.residual.Presentation.{I,S}
  Q : L₀.signs.Presentation.{I,U}
  cse : Regime
  [finiteSigns : Fintype (Signs.X A cse)]
  pattern : L₀.signs.Pattern cse
  plus : L₀.signs.special = true → P.p.component P.z ∈ (P.B.P P.x).family.plus
  reflects : cse = .regular → P.Reflects
  N : Lifts.{x,c} (Signs.X A cse)
  F : Type f
  D : Family.{x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} N F
  C : Signs.Coordinates A Q cse D.distinguished.loc
  inputs : D.Inputs
  cases : A₀.Assembled → Hf.FiniteTests → Spectrum.Tests (P := P₀) →
      (Signs.ArthurCase.{I,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,uSg,uHg,uSv,uHv,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux}
        A cse D ∨
       Signs.MokCase.{I,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,uSg,uHg,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux}
        A cse D) ∨
      (Signs.ArthurCompanion.{I,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,uSg,uHg,uSv,uHv,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux}
        A cse D ∨
       Signs.MokCompanion.{I,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,uSg,uHg,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux}
        A cse D)
  Treal : T₀.Packets.{I,K,B,u,S,L,J} M
  τ : D.A ≃ InfinitePlace P₀.K
  Rreal : ∀ v, RealInduction.{I,S,L,J,α,β,γ,δ,ε,η} (Treal.packet (τ v))
  ψ : ∀ v, (Rreal v).D.allowed → D.archTest v
  rows : ∀ J₀ : L₀.signs.Classes (P.B.P P.x).family,
      (∀ j, R₀.block (J₀.tag ((P.B.P P.x).family.classOf j)) = (P.B.P P.x).block j) →
      ∀ i : Signs.X A cse,
        let loc := D.distinguished.loc
        Signs.AtPacket Q J₀ (C.read (loc.fromN (loc.normalizer (N.u i)))) (P.p.component P.z) →
        Signs.AtPacket Q J₀ (C.read (loc.fromS (loc.semisimple (N.s i)))) (P.p.component P.z) →
        P.PacketRows D.distinguished i X.μ
          (factorChart P.positiveGroup P.negativeGroup X.first.β X.second.β) X.first.c X.second.c ∧
        (∀ v, ∃ Q' : TablePlace.{u,v,w,i,g,r,o,a},
          (Nonempty (FiniteLocal.Cover.{u,v,w,i,g,r,o,a,j,l,q} Q') ∨
           Nonempty (FiniteLocal.Inside.{u,v,w,i,g,r,o,a,l,q} Q')) ∧
          ∃ φ, Q'.SourceAt (D.aux v) i φ) ∧
        ∀ (j₀ : M.S →ₗ[Bit] A.S), Signs.FromLevi A M j₀ → Function.Injective j₀ →
          ∀ e : Signs.X A cse ≃ M.S, e i = 0 → (∀ y, j₀ (e y) = y.val - i.val) →
            ∀ v, Nonempty ((Rreal v).Localizes e.toEmbedding (D.arch v) (ψ v))

end TablePlace.SelectedTarget

/-- Normalize the projected comparison obtained from finite localization
and return its supported equality to the given packet table. -/
def SelectedFiniteStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure]
    [NonarchimedeanGroup P.H] (Y₀ : P.SelectedSource.{u,v,w,i,g,r,o,a,j',v',t'})
    (X : P.SelectedTarget.{u,v,w,i,g,r,o,a,h₁,j₁,b₁,z₁,e₁,p₁,t₁})
    (adm : ∀ d, IsAdmissible (Y₀.Y d)),
    P.B.Presents P.x → Y₀.Conditions.{u,v,w,i,g,r,o,a,j',v',t',j,l,q} →
    SelectedTest.{u,v,w,i,g,r,o,a,j',v',k',s',t',h₁,j₁,b₁,z₁,e₁,p₁,o₁,k₁,l₁,t₁} Y₀ X →
    X.FiniteRows.{u,v,w,i,g,r,o,a,j,l,q,x,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,I,S,L,J,U,K,B,O,α,β,γ,δ,ε,η,uSg,uHg,uSv,uHv,uFam,uGrp,uLeft,uRight,uBasis,uReg,uAux,j₁,b₁,h₁,z₁,e₁,p₁,t₁} →
      (∀ f, P.R.value P.p P.z (P.extend f) = Y₀.op adm (outerAverage P.c f)) ∧
      (∃ f, Y₀.op adm (outerAverage P.c f) ≠ 0) ∧
      (∀ f f', X.projected f f' → X.stable f' = Y₀.op adm f) ∧
      (∃ f, f ≠ 0 ∧ Y₀.op adm f = 1) ∧ InducedLabels.Supported P.R P.p P.z ∧
      ((∀ f, ∃ h, X.matchTest f h) → ∀ z, Proportional X.projected (Y₀.op adm) X.stable z → z = 1)

end Langlands.Endoscopy.Tempered
