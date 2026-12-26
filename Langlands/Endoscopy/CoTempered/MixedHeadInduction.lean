import Langlands.Endoscopy.CoTempered.MixedHeadDescent

/-! # The mixed comparison from induction and the determinant action -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR Parabolic
universe u v w i g r o a b l
namespace MixedHead
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x y z : Key K}
    {Z : Type b} {M : MixedBlocks Z} {b : Z × ℕ+ × ℕ+ → B.C.Block}

/-- Packet action at a disconnected group, or trivial determinant at a connected
remainder such as the group of degree zero. -/
def Determinant (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) : Prop :=
  (∃ t : B.S.DetTwist (B.P x).group, Nonempty (B.Action x t)) ∨
  (B.C.kind (B.P x).group ≠ .evenO ∧ ∀ s, (B.P x).family.det s = 0)

variable (D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B)
    (U : Maps (B.P x) (B.P y) (B.P z) M b) (F : Family B x y)

/-- Test-level data at one rank, without a twist comparison for either
formal operation or an identity of weighted packet characters. -/
structure InductionData where
  blocks : Multiset B.C.Block
  gl : GeneralLinearData.{u,v,w,l} B.C blocks
  J : Induction gl B.S (B.P x) (B.P y) F.character
  same : (B.P z).group = (B.P y).group
  descent : Descent D J same U
  principal : PrincipalRelations D U
  actions : B.C.kind (B.P y).group = .evenO → Determinant B x ∧ Determinant B y ∧ Determinant B z

variable {D F}

/-- These are the coordinates used by selection at the smaller rank and
restriction of the marked generator at the larger rank. -/
structure Maps.Records (Q : Comparison x y z D M F) : Prop where
  erase : Q.erase = U.P.erase
  correct : Q.correct = U.correct
  generator : Q.generator = U.generator
  old : ∀ j, Q.erase (e (U.P.keep j)) = e j
  drop : Q.erase (e (U.P.added ())) = 0
end MixedHead

open MixedHead in
/-- Construct the mixed comparison with the chosen coordinates. The two
commutations with determinant twist follow from the ordinary trace and
component support of the constant term. -/
def MixedHeadInductionStatement : Prop :=
  MixedHeadDescentStatement.{u,v,w,i,g,r,o,a,b,l} →
  MixedHeadTransferStatement.{u,v,w,i,g,r,o,a} → MixedKernelStatement.{g,r,r} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {x y z : Key K} {Z : Type b} {M : MixedBlocks Z} {b : Z × ℕ+ × ℕ+ → B.C.Block}
    {U : Maps (B.P x) (B.P y) (B.P z) M b} {F : Family B x y},
    U.Laws → B.Presents x → x.G.Tempered x.ψ → B.Presents z → z.G.Tempered z.ψ →
    D.ECR2 x → D.ECR2 z → MixedHead.InductionData.{u,v,w,i,g,r,o,a,b,l} D U F →
    ∃ Q : Comparison x y z D M F, U.Records Q

end Langlands.Endoscopy.CoTempered
