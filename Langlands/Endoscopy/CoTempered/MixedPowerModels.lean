import Langlands.Endoscopy.CoTempered.MixedLeviOrdered
import Langlands.Endoscopy.CoTempered.MixedPowerRow
import Langlands.Endoscopy.Classification.ResidualTwists

/-! # Operator inputs to the mixed comparison on the given Jacquet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Langlands.Correspondence Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Parameter Parameter.LocalKind MixedPlane PacketCoordinates
open scoped Classical
universe u g r i o w t v k a l s h m y₁ z₁ f j₁ z₂ uc ul b₁ e₁ j₂ m₁ s₁ n s₂ f₀ b₀ d₀ z₀
set_option maxHeartbeats 9000000
namespace MixedPowerRow

/-- A one-block realization and the pairing normalization of the identity
parabolic at its residual key. -/
structure Operators {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table K) S) {x : Key K}
    (p : (L.table K).Presentation x) : Prop where
  empty : ResidualScalars (L.ops K) (PacketTable.Presentation.whole (L.table K) p.residual)
  det : p.residual.G ≠ Index.splitEven 0 → (L.table K).HasDetAction p.residual
  lifts : Nonempty (OrderedLifts.Realization.{u,t,v,k,i,g,r,o,a,l,f₀,b₀,d₀,z₀} A (L.ops K) p)

/-- Comparisons on the supplied table and operators only for the smaller
presentations arising from the compatible coordinates. -/
def Comparisons {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S}
    {U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree}
    (M : (L.table G.extension).TensorCatalog A.M.rep)
    {W : Type w} [DecidableEq W]
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
      (starScope L G (A.domain (L.ops G.extension)))}
    {Z : StarRowLabels (L := L) (G := G) (A := A) c} (H : StarPowerRow c U Z)
    (C : StarChain c.X.φ₀ c.X.p₀) : Prop :=
  letI := (fieldData c.X.D.factors.F c.X.D.factors.E).topology
  ∃ J : TableJacquetData (L.table G.extension) c.X.D.factors.E.field W, J.Actual H.T.jac ∧
    ∀ D : MixedScalar.Coordinates L c C,
      @MixedScalar.Coordinates.ρ.{u,g,r,i,o,w,t,v,k,a,l} V _ _ L G.extension Λ S W _
        (starScope L G (A.domain (L.ops G.extension))) c C D = c.blocks.weilFamily.rep →
      (∀ δ, Z.Z.f δ = C.ρ ↔ δ = D.b) → MixedKeys.TensorTraces c D.names.block → D.names.flip = M.exchange →
      (∃ line : W → M.T, ∀ z, M.shape (D.names.block z) = (line z.1,z.2)) →
      ∀ P : MixedKeys.Pair c D.names (MixedShift.replacement c.X C id rfl rfl),
        Operators.{u,g,r,i,o,t,v,k,a,l,f₀,b₀,d₀,z₀} (L := L) A P.p ∧
        ∃ Ω : MixedTail.Scope H.T.spectrum,
          MixedHead.Comparisons.{u,g,r,i,o,w,t,v,k,a,l,h,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n,u,s₂}
            (T := H.T) (A := D) P J Ω c.blocks.weilFamily
end MixedPowerRow

/-- Supply the signed identities and the paired extension tests at the
smaller mixed key in the common field. -/
def MixedPowerModelsStatement : Prop :=
  MixedLeviOrderedStatement.{u,t,v,k,i,g,r,o,a,l,f₀,b₀,d₀,z₀} →
  MixedLeviOrdered.Lemmas.{u,t,v,k,i,g,r,o,a,l,f₀,b₀,d₀,z₀} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    {A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S}
    {U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree}
    (M : (L.table G.extension).TensorCatalog A.M.rep), L.PacketInput G →
    (L.table G.extension).TrivialEndpoint → OrderedSwap.Reflections (L.table G.extension) →
    ∀ {W : Type w} [DecidableEq W]
      {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops G.extension) S W
        (starScope L G (A.domain (L.ops G.extension)))}
      {Z : StarRowLabels (L := L) (G := G) (A := A) c} (H : StarPowerRow c U Z)
      (C : StarChain c.X.φ₀ c.X.p₀),
    MixedPowerRow.Comparisons.{u,g,r,i,o,w,t,v,k,a,l,s,h,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n,s₂,f₀,b₀,d₀,z₀} M H C →
    MixedPowerRow.Models.{u,g,r,i,o,w,t,v,k,a,l,s,h,m,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁,n,s₂} M H C

#check MixedPowerModelsStatement
end Langlands.Endoscopy.CoTempered
