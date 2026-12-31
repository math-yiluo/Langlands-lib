import Langlands.Endoscopy.Classification.ProductSeries
import Langlands.Endoscopy.Classification.LateProductTests

/-! # Stable matching for the provisional product comparison -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.DiscreteSamples.ProductData
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
universe u v w i g r o a b' c d' j' h l' t' p' d b m n k l j t e p q z s₀ c₁ c₂ α β

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {X : B.Transfers.{u,v,w,i,g,r,o,a}} {C : X.DiscreteSamples.{u,v,w,i,g,r,o,a,b',c,d'} x}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places}
    (P : C.ProductData.{u,v,w,i,g,r,o,a,b',c,d',0,j',h,l',t',p'} T)
    (M : P.assembly.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})

/-- Ordinary discrete parts over the Hecke class of the given blocks. -/
abbrev Fibre :=
  let ψ := M.embed.parameter D.blocks P.assembly.degree
  ↥(M.discrete.parts M.transfer.transfer.val (M.P.t ψ) (M.P.c ψ))

/-- Use the same row assignment at all tests. At each triple the stable
transfers and the individual character expansions refer to one adelic test. -/
def StableProducts : Prop :=
  ∃ R : P.FibreRows (fun a : P.Fibre M => M.discrete.mult a.val),
    ∀ C₀ U' C', M.system.Expansions M.I M.levels M.stable C₀ U' C' →
    ∀ f, (x.G.kind = .evenO → B.S.OnComponent 0 f) → ∀ (t₀ : P.U.Tests) (w₀ : T.Tests),
      ∃ (F : M.X.D.space) (scale : ℂ), scale ≠ 0 ∧
        R.Expands f t₀ w₀ scale (fun a => M.discrete.character a.val F) ∧
        P.assembly.SeparateTransfers.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β}
          M P.signs C' F (fun y => scale * P.transferTerm f t₀ w₀ y)

/-- The identity on connected tests, with no restriction at the
non-even-orthogonal groups. -/
def Connected : Prop :=
  ∀ f, (x.G.kind = .evenO → B.S.OnComponent 0 f) → ∀ (t₀ : P.U.Tests) (w₀ : T.Tests),
    Late.cosetValue D.blocks x.G.kind (fun y => P.gl y f * P.coefficient t₀ w₀ y) 0 =
      componentFactor D.blocks x.G.kind * P.spectral t₀ w₀ f

variable {P M}

theorem Connected.projected_of_ne (H : P.Connected) (hn : x.G.kind ≠ .evenO) : P.Projected := by
  intro t₀ w₀
  exact ⟨fun f hf => H f hf t₀ w₀, fun he => (hn he).elim⟩

theorem StableProducts.of_average
    (H : P.StableProducts.{u,v,w,i,g,r,o,a,b',c,d',j',h,l',t',p',d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β} M)
    (transfer : LateProductTestsStatement.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β})
    (A : P.assembly.OrdinaryAverage.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β} M P.signs) :
    P.Connected := by
  obtain ⟨R,tests⟩ := H
  intro f hf t₀ w₀
  obtain ⟨F,scale,hs,hχ,ht⟩ := tests A.C A.U' A.C' A.expansions f hf t₀ w₀
  have htest := transfer P.assembly M P.signs A.C A.U' A.C' A.expansions F _ ht
  exact R.connected hχ hs (A.evaluates F _ htest).2

theorem StableProducts.connected
    (H : P.StableProducts.{u,v,w,i,g,r,o,a,b',c,d',j',h,l',t',p',d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β} M)
    (transfer : LateProductTestsStatement.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β})
    (avg : StableHeckeSquaresStatement.{u,v,w,i,g,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β})
    (fib : LateHeckeFibreStatement.{α,β,b,d})
    (values : LateStableValuesStatement.{u,v,w,i,g,r,o,d,b,m,n,j,t,k,e,p,q,z,s₀,c₁,c₂})
    (eval : LateStableEvaluationStatement.{u,v,w,i,g,r,o,d,b,m,n})
    (odd : Late.OddPairs P.factors) : P.Connected := by
  obtain ⟨A⟩ := (avg fib values eval P.assembly M P.factors P.signs odd).1
  exact H.of_average transfer A

end Langlands.Endoscopy.Classification.PacketTable.Transfers.DiscreteSamples.ProductData
