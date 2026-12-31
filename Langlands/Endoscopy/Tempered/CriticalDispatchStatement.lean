import Langlands.Endoscopy.Tempered.CriticalComparisonStatement
import Langlands.Endoscopy.Tempered.CriticalIsolatedStatement

/-! # The restricted step with the determinant obstruction separated -/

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
open Langlands.Stabilization.StandardModel

set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000

/-- A principal comparison also suffices for a single symplectic double when
its opposite plane has no reflection. Retain the original restricted
conclusions on the complementary range. -/
def CriticalRow.Dispatch {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P) : Prop :=
  P.CriticalDegree E.setting E.simple ∧ E.Reads ∧
  (¬ (E.Single ∧ E.L.OddOrthogonal) →
    E.Restricted.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,0,0,Z,T,Q}) ∧
  (E.Single → E.L.OddOrthogonal →
    E.Principal.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,0,0,Z,T,Q}) ∧
  (E.Principal.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,0,0,Z,T,Q} ∨
   E.Companion.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,0,0,Z,T,Q})

/-- The restricted field quantifies over all matched rows for this system. -/
def CriticalDomain.beforeTempered
    {F : Type u} [Group F] [TopologicalSpace F] {A : LocalSystem.{u,v,w,i,g,r,o,a} F}
    (𝒜 : CriticalDomain.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} A)
    (late spectral : Index (Quadratic F) → Prop) : Comparisons F where
  restricted H := ∀ (site : CriticalSite A H) (E : site.Row), 𝒜 site E →
    E.Dispatch.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,Z,T,Q}
  late := late
  spectral := spectral

/-- Require the model for just the applicable alternative at each row. -/
def CriticalDomain.Models
    {F : Type u} [Group F] [TopologicalSpace F] {A : LocalSystem.{u,v,w,i,g,r,o,a} F}
    (𝒜 : CriticalDomain.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} A)
    (spectral : Index (Quadratic F) → Prop) (N : ℕ) : Prop :=
  ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,V₁,0}) (σ : SigmaStatement)
    (H : Index (Quadratic F)), H.degree = N →
  ∀ (P : CriticalSite A H) (E : P.Row), 𝒜 P E →
  ∀ (assembled : E.simple.Assembled), E.places.FiniteTests → Spectrum.Tests (P := E.setting) →
  ∀ (deg : P.place.CriticalDegree E.setting E.simple), P.Lower spectral →
    (¬ (E.Single ∧ E.L.OddOrthogonal) →
      E.Predictions.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
        V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁,q₁,t₁,z₁,b₁,z₂,Z,T,Q,y,d₁,a₁,b₂,c₁,y₁,n₁,g₁,uχ}
        hs ha σ assembled deg) ∧
    (E.Single → E.L.OddOrthogonal →
      E.Isolated.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
        V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁,q₁,t₁,z₁,b₁,z₂,d₁,a₁,b₂,c₁,y₁,uχ} hs ha σ assembled deg)

/-- The comparison before the tempered step and its finite test consequence. -/
def CriticalDispatchStatement : Prop :=
  ∀ {F : Type u} [Group F] [TopologicalSpace F] (A : LocalSystem.{u,v,w,i,g,r,o,a} F)
    (𝒜 : CriticalDomain.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} A)
    (late spectral : Index (Quadratic F) → Prop) (N : ℕ),
    𝒜.Models.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
      V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁,q₁,t₁,z₁,b₁,z₂,Z,T,Q,y,d₁,a₁,b₂,c₁,y₁,n₁,g₁,uχ}
      spectral N →
    let C := 𝒜.beforeTempered.{u,v,w,i,g,r,o,a,I,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,Z,T,Q}
      late spectral
    ∀ H, H.degree = N → (A.componentClaims C).Below H → C.restricted H ∧
    ∀ (site : CriticalSite A H) (E : site.Row), 𝒜 site E →
      let P := site.place
      ∀ [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure] [NonarchimedeanGroup P.H],
        ∃ y, E.Selects y ∧
          E.FiniteAt.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,
            j,l,q,L,J₀,a₂,a₃,a₄,a₅,a₆,a₇,j',v',j₁,b₃,h₁,z₃,e₁} y

end Langlands.Endoscopy.Tempered
