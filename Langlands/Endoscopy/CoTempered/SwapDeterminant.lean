import Langlands.Endoscopy.CoTempered.TerminalDeterminant
import Langlands.Endoscopy.Classification.SwapReindex
import Langlands.Endoscopy.Tempered.ResidualNaturalityStatement

/-! # Determinant action on the co-tempered packet -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Langlands.Aubert.Twisted Packet Tempered
open scoped Classical
universe u v w i g r o l j

namespace SwapDeterminant
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}

/-- Use the same determinant permutation after identifying the two group indices. -/
def transported (X : B.Swap x) (t : B.S.DetTwist (B.P X.original).group) :
    B.S.DetTwist (B.P x).group :=
  (show (B.P X.original).group = (B.P x).group from
    B.unique ((B.group_eq X.original).trans (B.group_eq x).symm)) ▸ t

/-- The action needed on the input row is the tempered one. The terminal
comparison is on the classes of this row in the target group coordinates. -/
structure Data (M : B.Models) (X : B.Swap x) where
  D : IndexTwo (B.group x).identity.toSubgroup
  t : B.S.DetTwist (B.P X.original).group
  a : B.Action X.original t
  pair : ∀ b : X.old.Occ, TerminalDeterminant.Pair.{g,r,j} D (M (B.P x).group)
    (X.old.label b) (X.old.label (a.perm b))

/-- Representative chosen by the parameter determinant. -/
def shift {M : B.Models} {X : B.Swap x} (T : Data.{u,v,w,i,g,r,o,j} M X)
    (s : A (B.P x).I) : (B.group x).X := if s ∈ (B.P x).family.plus then 1 else T.D.ε

end SwapDeterminant
open SwapDeterminant

/-- A common terminal comparison on every tempered determinant pair induces
an action on the assigned co-tempered packet and the residual component rule. -/
def SwapDeterminantStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {R : InfinitesimalData.{u,v,w,l} B.C} (X : B.AubertRow R x) (M : B.Models),
    X.Assigned (B.duality M) → Nonempty X.swap.Blocks →
    B.C.kind (B.P x).group = .evenO → (B.group x).haar.Regular →
    ∀ T : Data.{u,v,w,i,g,r,o,j} M X.swap,
      Nonempty (B.Action x (transported X.swap T.t)) ∧
      ∀ s, ResidualComponent B x s (shift T s)

end Langlands.Endoscopy.CoTempered
