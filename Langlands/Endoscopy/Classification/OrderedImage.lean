import Langlands.Endoscopy.Classification.OrderedLifting

/-! # Pure tensor generation on the orbital integral image -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers
open Packet HarmonicAnalysis
universe u v w i g r o a

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I}

namespace OrderedCuts
variable (Y : OrderedCuts D x s)

abbrev Grid := Y.groupOrbits.Regular → Y.groupOrbits.Regular → ℂ

/-- Evaluate the positive and negative orbits independently. Only diagonal
entries occur in the original matching condition. -/
def grid (k : ProductTest D x s) : Y.Grid := fun i j =>
  Distribution.tensor ((B.group (D.choice x s).pos.key).orbital (Y.groupOrbits.pos i))
    ((B.group (D.choice x s).neg.key).orbital (Y.groupOrbits.neg j)) k

/-- Prescribe values of the source orbital sums on the original row set. -/
def Attained (v : Y.groupOrbits.Regular → ℂ) : Prop :=
  ∃ f, B.S.Support (B.P x) s f ∧ ∀ δ, (B.group x).orbital (Y.groupOrbits.source δ) f = v δ

/-- The diagonal of every product of a column and a row is attained. -/
def Rectangular (M : Y.Grid) : Prop :=
  ∀ i j, Y.Attained fun δ => M δ j * M i δ

/-- Weighted exchange symmetry, with the diagonal tests for polarization. -/
def Exchange (M : Y.Grid) : Prop :=
  ∃ (e : Equiv.Perm Y.groupOrbits.Regular) (c : Y.groupOrbits.Regular → ℂˣ),
    (∀ i j, (c j : ℂ) * M i (e j) = (c i : ℂ) * M j (e i)) ∧
    ∀ i j, Y.Attained fun δ =>
      ((c i : ℂ) * M δ (e i) + (c j : ℂ) * M δ (e j)) * (M i δ + M j δ)

/-- It suffices to decompose the full matrix of orbital values into blocks
with one of the two closure properties. -/
def GridSpan : Prop :=
  ∀ k ∈ connectedProducts D x s, Y.InImage k →
    Y.grid k ∈ Submodule.span ℂ {M | (∃ h ∈ connectedProducts D x s, Y.grid h = M) ∧
      (Y.Rectangular M ∨ Y.Exchange M)}

end OrderedCuts

/-- An orbital criterion for spanning the actual matching image by single tensors. -/
def OrderedImageStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I} (Y : OrderedCuts D x s),
    Y.GridSpan ↔ Y.PureImage

end Langlands.Endoscopy.Classification.PacketTable.Transfers
