import Langlands.Endoscopy.CoTempered.OrderedResidual

/-! # Ordered product transfer at a specified source packet -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification Packet HarmonicAnalysis ECR ECR.Parabolic
open PacketTable.Transfers CoTempered.OrderedResidual
universe u v w i g r o a

/-- Full matches give equal orbital rows. In the reverse direction it
suffices to recognize a match with a single tensor. -/
def ProductRows {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : D.OrderedCuts x s) : Prop :=
  ∀ f, B.S.Support (B.P x) s f →
    (∀ k, Connected D x s k → (D.E x s).transfer.matching _ _ _ (D.E x s).xi f k →
      Y.groupOrbits.Matches f (toKeys D x s k)) ∧
    (∀ t : (D.E x s).Tests, Y.groupOrbits.Matches f (OrderedCuts.pair t) → (D.E x s).Matches f t)

/-- Transfer on connected products is equivalent to all finite lengths.
On a generated grid it suffices to know the identity at length one. -/
def OrderedProductStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (x : Key K) (s : A (B.P x).I) (L : B.S.PacketAt.{u,v,w,i,g,max g (r+1),o} (B.P x)),
    (ProductECR B L (D.E x s) ↔ ∀ n, TensorRelation L (D.E x s) n) ∧
    ∀ (Y : D.OrderedCuts x s), ProductRows Y → Y.GridSpan →
      (ProductECR B L (D.E x s) ↔ ECR2Statement L (D.E x s))

end Langlands.Endoscopy.Generic
