import Langlands.Endoscopy.Classification.OrderedLevi
import Langlands.HarmonicAnalysis.GroupAction

namespace Langlands.Endoscopy.Classification

open Filter HarmonicAnalysis Packet
open scoped _root_.Topology
universe u v w i g r o a

/-- Pointwise contraction of the radical inside the acting group. -/
def LocalGroup.Cut.Contracts {L : LocalGroup.{g}} {H : OpenSubgroup L.X}
    (C : LocalGroup.Cut L H) (b : Subgroup.center C.M) : Prop :=
  ∀ u : C.U, Tendsto (fun n : ℕ => b.val.val ^ n * u.val * (b.val.val ^ n)⁻¹) atTop (𝓝 1)

namespace PacketTable.Transfers

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I}

/-- Each ambient radical lies in the identity component of the packet group. -/
def OrderedCuts.ConnectedRadicals (Y : OrderedCuts D x s) : Prop :=
  ∀ p, ∀ u : (Y.ambient.cut p).U, u.val.val ∈ (B.group x).identity

/-- Component support of the normalized constant term and its even translates.
Contraction is one sufficient condition for the radical hypothesis. -/
def OrderedSupportStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : OrderedCuts D x s),
    ((B.C.kind (B.P x).group = .evenO → s ∉ (B.P x).family.plus →
      ∀ p, ∃ b, (Y.ambient.cut p).Contracts b) → Y.ConnectedRadicals) ∧
    (Y.ConnectedRadicals → Y.PreservesSupport) ∧
    ∀ p h, Y.Supported p h → ∀ (b : (Y.ambient.cut p).M) (n : ℕ),
      Y.Supported p (GroupAction.leftTests (b ^ (2 * n)) h)

end PacketTable.Transfers
end Langlands.Endoscopy.Classification
