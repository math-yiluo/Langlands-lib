import Langlands.Endoscopy.Classification.AuxiliaryLocalRows
import Langlands.Endoscopy.Classification.PadicHeckeForms

/-! # Auxiliary inputs for products of squares from the p-adic induction -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Langlands.Endoscopy.Classification
open Langlands.Weil.Local GlobalPacket Tempered Tempered.InducedLabels LocalSystem
open scoped Classical
universe u v w i r o a l b m d h f j k n z y s t q e₀ j₀ z₀ b₀ l₀
  d₁ b₁ m₁ n₁ k₁ l₁ j₁ t₁ e₁ p₁ q₁ z₁ s₁ c₁ c₂ α β
variable {W : Type u} [Group W] [TopologicalSpace W]

/-- Simple lifts and places, with early data at the auxiliary keys and a
stable test construction for the resulting assemblies. The transfers in
those tests are fixed before the sign-defined subsets are installed. -/
def LocalSystem.EarlySources (L : LocalSystem.{u,v,w,i,u,max (u+1) r,o,a} W)
    (G : Index (Quadratic W)) (ψ : G.Param) : Prop :=
  ∃ (D : (L.table G.extension).SimpleLifts.{u,v,w,i,u,max (u+1) r,o,0} (G.key ψ))
    (T : D.Places) (U : ∀ v, (T.aux v).table.Transfers.{u,v,w,i,u,max (u+1) r,o,a}),
    (∀ v, (U v).Early.{u,v,w,i,u,r,o,a,u,l,b,m,d} (T.aux v).key) ∧
    ∀ (R : T.Rows.{u,v,w,i,u,max (u+1) r,o,0,l})
      (A : PacketTable.SimpleLifts.Assembly (T.withSigns R)),
      ∃ (M : A.globalization.HeckeSetup.{u,v,w,i,u,max (u+1) r,o,d₁,b₁,l₁,α,β})
        (Q : PairFactors D.blocks) (η : Q.Signs), Late.OddPairs Q ∧
        A.SquareTests.{u,v,w,i,u,max (u+1) r,o,a,d₁,b₁,m₁,n₁,k₁,l₁,j₁,t₁,e₁,p₁,q₁,z₁,s₁,c₁,c₂,α,β}
          M (L.transfer G.extension) U η

/-- At the auxiliary place only the smaller conclusions are taken from the
induction. The simultaneous early steps supply the local transfer input.
At the distinguished place the same hypotheses on the auxiliary transfers
suffice to use the sign-defined assembly in the ordinary square comparison. -/
def PadicAuxiliarySourcesStatement : Prop :=
  (∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (L : LocalSystem.{u,v,w,i,u,max (u+1) r,o,a} (localWeilGroup F))
    (C : Comparisons (localWeilGroup F)) (G : Index (Quadratic (localWeilGroup F)))
    (row : TablePlace.{u,v,w,i,u,max (u+1) r,o,a} → Prop → Prop) {N : ℕ},
    PadicCoPrinciples.{u,v,w,i,r,o,a,l,d,y,s,t,q} row →
    L.PadicRowsThrough.{u,v,w,i,r,o,a,l,b,m,d,h,f,j,k,n,z,y,s,t,q,e₀,j₀,z₀,b₀,l₀} F C row N →
    G.degree ≤ N →
    (L.row.componentClaims
      (L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C)).Below G →
    ∀ ψ, (L.transfer G.extension).Early.{u,v,w,i,u,r,o,a,u,l,b,m,d} (G.key ψ)) ∧
  (PrincipalReductionStatement.{u,v,w,i,u,max (u+1) r,o,a,u,d,l} →
   OrderedAubertStatement.{u,v,w,i,u,max (u+1) r,o,a,l} →
   ∀ {W : Type u} [Group W] [TopologicalSpace W]
    (L : LocalSystem.{u,v,w,i,u,max (u+1) r,o,a} W) (G : Index (Quadratic W)) (ψ : G.Param),
    L.EarlySources.{u,v,w,i,r,o,a,l,b,m,d,d₁,b₁,m₁,n₁,k₁,l₁,j₁,t₁,e₁,p₁,q₁,z₁,s₁,c₁,c₂,α,β} G ψ →
    L.SquareSources.{u,v,w,i,u,max (u+1) r,o,a,d₁,b₁,m₁,n₁,k₁,l₁,j₁,t₁,e₁,p₁,q₁,z₁,s₁,c₁,c₂,α,β,l}
      G ψ)

end Langlands.Endoscopy.Classification
