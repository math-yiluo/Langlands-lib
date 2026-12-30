import Langlands.Endoscopy.Tempered.CriticalPredictionsStatement

/-! # The restricted step at a fixed degree from finite predictions -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification
open Generic WeakGlobalization HarmonicAnalysis

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe V₁ p₁ p₂ p₃ r₁ u₁ v₁ w₁ q₁ t₁ z₁ b₁ z₂
universe Z T Q y d₁ a₁ b₂ c₁ y₁ n₁ g₁
universe j l q L J₀ a₂ a₃ a₄ a₅ a₆ a₇ j' v' j₁ b₃ h₁ z₃ e₁ uχ

set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
/-- For a local system at degree `N`, use the same finite predictions for the
restricted comparison and the simultaneous finite-place test conclusion. -/
def CriticalComparisonStatement : Prop :=
  ∀ {F : Type u} [Group F] [TopologicalSpace F] (A : LocalSystem.{u,v,w,i,g,r,o,a} F)
    (𝒜 : CriticalDomain.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} A)
    (late spectral : Index (Quadratic F) → Prop) (N : ℕ),
    𝒜.Predictions.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁,q₁,t₁,z₁,b₁,z₂,Z,T,Q,y,d₁,a₁,b₂,c₁,y₁,n₁,g₁,uχ}
      spectral N →
    let C := 𝒜.comparisons.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,0,0,Z,T,Q}
      late spectral
    ∀ H, H.degree = N → (A.componentClaims C).Below H → C.restricted H ∧
    ∀ (site : CriticalSite A H) (E : site.Row), 𝒜 site E →
      let P := site.place
      ∀ [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure] [NonarchimedeanGroup P.H],
        P.B.Presents P.x → P.CriticalDegree E.setting E.simple ∧
        ∃ y, E.Selects y ∧
          E.FiniteAt.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
            j,l,q,L,J₀,a₂,a₃,a₄,a₅,a₆,a₇,j',v',j₁,b₃,h₁,z₃,e₁} y

end Langlands.Endoscopy.Tempered
