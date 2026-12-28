import Langlands.Endoscopy.Tempered.CriticalProductionStatement
import Langlands.Endoscopy.Tempered.CriticalFiniteStatement

/-! # The early comparison and the selected finite-place test -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification WeakGlobalization
open Langlands.Stabilization.StandardModel MeasureTheory HarmonicAnalysis

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n M Z T Q U₁ V₁
universe j l q L J₀ α β γ δ ε η j' v' j₁ b₁ h₁ z₁ e₁

open Langlands.Stabilization Langlands.Stabilization.Global
universe y d₁ a₁ b₂ c₁ y₁ n₁ g₁

/-- At fixed degree, with no use of the later comparison, specialize all
three row constructions and pass to the projected local identities. -/
def CriticalRestrictedStatement : Prop :=
  FamilyHeckeStatement.{B,M,U₁,U₁,V₁,Z,T,Q,y,d₁,a₁,b₂,c₁,y₁,n₁,g₁} →
  FamilyCofinalStatement.{B,M,U₁,U₁,V₁,Z,T,Q,y,d₁,a₁,b₂,c₁,y₁,n₁} →
  ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{U₁,V₁,0}) (σ : SigmaStatement)
    (_probes : FamilyHeckeLemmas.{B,M,U₁,U₁,V₁,Z,T,Q,y,d₁,a₁,b₂,c₁,y₁,n₁,g₁})
    (_rows : FamilyCofinalLemmas.{B,M,U₁,U₁,V₁,d₁,a₁,b₂,c₁,y₁,n₁})
    {F : Type u} [Group F] [TopologicalSpace F] (A : LocalSystem.{u,v,w,i,g,r,o,a} F)
    (𝒜 : CriticalDomain.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} A)
    (late spectral : Index (Quadratic F) → Prop) (H₀ : Index (Quadratic F)),
    𝒜.Supplied.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      U₁,V₁,Z,T,Q,y,M,d₁,a₁,b₂,c₁,y₁,n₁,g₁} hs ha σ spectral H₀.degree →
    let C := 𝒜.comparisons.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,M,Z,T,Q}
      late spectral
    ∀ H, H.degree = H₀.degree → (A.componentClaims C).Below H → C.restricted H ∧
    ∀ (site : CriticalSite A H) (E : site.Row), 𝒜 site E →
      let P := site.place
      ∀ [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure] [NonarchimedeanGroup P.H],
        P.B.Presents P.x → P.CriticalDegree E.setting E.simple ∧
        ∃ y, E.Selects y ∧
          E.FiniteAt.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
            j,l,q,L,J₀,α,β,γ,δ,ε,η,j',v',j₁,b₁,h₁,z₁,e₁} y

end Langlands.Endoscopy.Tempered
