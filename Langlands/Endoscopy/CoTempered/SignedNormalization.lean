import Langlands.Endoscopy.CoTempered.PacketCharts
import Langlands.Endoscopy.CoTempered.SwapGeometry
import Langlands.Endoscopy.Classification.LeviSignedTrace

/-! # The signed action and the residual scalar on both sides of the swap -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification
universe u v w i g r o a l

namespace PacketCoordinates
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {x : Key K} (R : D.Operators) (p : B.Presentation x)

/-- The unpaired operator laws and the product character identities for
one system of Levi twists, before identifying the paired extensions. -/
def SignedData : Prop :=
  (∀ c, R.NormalizedUnit p c ∧ ∃ T : R.Translates p c, T.Natural ∧ T.Composes) ∧
    ∃ (U : R.linear.Twists p) (F : R.LeviFactors p), R.SignedLifts p U ∧
      (∀ j, Function.Involutive (U.θ (p.gl j))) ∧ ∀ w s, F.ProductIdentity U w s

end PacketCoordinates
open PacketCoordinates

/-- The twisted product comparison yields the two packet action conditions
both for the co-tempered presentation and for its tempered counterpart. -/
def SignedNormalizationStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)), L.PacketInput G → L.TemperedInput G →
    (∀ ψ, G.CoTempered ψ → (L.transfer G.extension).ECR2 (G.key ψ)) →
    ∀ {K : Option (Quadratic W)}
      (U : PacketTable.AubertFamily.{u,v,w,i,g,r,o,l} (L.table K) G.degree),
      U.Assigned → ∀ (x : Key K) (p : (L.table K).Presentation x),
      let R := L.ops K
      (InRange G x → p.residual.G.CoTempered p.residual.ψ → SignedData R p →
        Normalized R p ∧ ResidualScalars R p) ∧
      (p.residual.G.degree ≤ G.degree → p.residual.G.Tempered p.residual.ψ →
        SignedData R p → Normalized R p ∧ ResidualScalars R p)

end Langlands.Endoscopy.CoTempered
