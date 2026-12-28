import Langlands.Endoscopy.Tempered.CriticalStepStatement
import Langlands.Endoscopy.Classification.ResidualKernel
import Langlands.Endoscopy.Classification.LocalReferenceImage

/-! # Residual and global inputs to the projected comparison -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification WeakGlobalization

universe u v w i g r o a I K B O x S U c G V f h s b W Y k R d m n
universe M J Z T Q b₁ c₁ d₁

/-- Geometry for passing from one matching pair to the allowed sums at
the proper residual parameter. No charts are required if only single
pairs are used. -/
def TablePlace.ResidualCharts (P : TablePlace.{u,v,w,i,g,r,o,a})
    (D : P.x.G.ProperLevi) (allowed : ℕ → Prop) : Prop :=
  (∃ n, n ≠ 1 ∧ allowed n) →
  ∀ q : Key P.K, q.G = D.residual → q.G.Smaller P.x.G → q.G.Tempered q.ψ →
    ∀ z, ∃ (Y : P.D.OrderedCuts q z)
      (A : PacketTable.Transfers.ReferenceChart.{u,v,w,i,g,r,o,a,b₁,c₁,d₁} P.D q z),
      Y.KernelRows ∧ CoTempered.OrderedResidual.Geometry Y ∧ A.Generated

/-- The residual relations and the case input to the projected application
use the same local system. Both ordered factors of a residual parameter
are below the ambient degree, including at a central representative. -/
def CriticalProjectionStatement : Prop :=
  ∀ {F : Type u} [Group F] [TopologicalSpace F] (L : LocalSystem.{u,v,w,i,g,r,o,a} F)
    (𝒜 : CriticalDomain.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} L)
    (late spectral : Index (Quadratic F) → Prop) (H : Index (Quadratic F)),
    let C := 𝒜.comparisons.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,J,Z,T,Q}
      late spectral
    (L.componentClaims C).Below H → C.restricted H →
    ∀ (site : CriticalSite L H) (E : site.Row), 𝒜 site E →
    let P := site.place
    ∀ (D : P.x.G.ProperLevi) (allowed : ℕ → Prop),
      P.ResidualCharts.{u,v,w,i,g,r,o,a,b₁,c₁,d₁} D allowed →
      (∀ q : Key P.K, q.G = D.residual → q.G.Smaller P.x.G → q.G.Tempered q.ψ → P.D.ECR2 q) ∧
      (∀ q : Key P.K, q.G = D.residual → q.G.Smaller P.x.G → q.G.Tempered q.ψ →
        ∀ z n, n ≠ 1 → allowed n → ECR.Parabolic.TensorRelation (P.B.packet q) (P.D.E q z) n) ∧
      (E.simple.Assembled → E.places.FiniteTests → Spectrum.Tests (P := E.setting) →
        E.Principal.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,J,Z,T,Q} ∨
        E.Companion.{u,v,w,i,g,r,o,a,I,K,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n,M,J,Z,T,Q})

end Langlands.Endoscopy.Tempered
