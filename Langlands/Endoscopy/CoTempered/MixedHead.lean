import Langlands.Endoscopy.Classification.LocalIntertwining
import Langlands.Endoscopy.CoTempered.MixedInduction

/-! The non-tempered heads in the mixed packet of AGIKMS §7.6. -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR SmoothRep
open scoped Classical

universe u v w i g r o a b
namespace MixedHead
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} (x y z : Key K)

/-- The packet at `z` is on the same group as the mixed packet at `y`. -/
def identify (h : (B.P z).group = (B.P y).group) :
    B.S.Irr (B.P z).group ≃ B.S.Irr (B.P y).group :=
  Equiv.cast (congrArg B.S.Irr h)

/-- The formal character of the corresponding irreducible on the mixed group. -/
def diagonal (h : (B.P z).group = (B.P y).group) (π : B.S.Irr (B.P z).group) :
    B.S.Irr (B.P y).group →₀ ℂ := Finsupp.single (identify y z h π) 1

/-- The standard modules and their characters. The coefficient at the simple head
is a Jordan–Hölder multiplicity. -/
structure Family (B : PacketTable.{u,v,w,i,g,r,o} K) (x y : Key K) where
  standard : (B.packet x).Occ → StandardModule.{g,r} (B.group y).X
  quotient : (B.packet x).Occ → B.S.Irr (B.P y).group
  head : ∀ j, (quotient j).val = (standard j).label
  distinct : Function.Injective quotient
  once : ∀ j, (standard j).factors (quotient j).val = 1
  positive : ∀ j, ¬ (B.group y).Tempered (quotient j)
  other : ∀ j (π : LocalGroup.Irr.{g,r} (B.group y)),
    (standard j).factors π.val ≠ 0 → π ≠ quotient j → (B.group y).Tempered π
  character : B.S.Irr (B.P x).group → B.S.Irr (B.P y).group →₀ ℂ
  factors : ∀ j, Finsupp.mapDomain (fun π => π.val) (character ((B.packet x).label j)) =
    ((standard j).factors).mapRange (Int.cast : ℤ → ℂ) (Int.cast_zero)

variable (D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B)
  {Z : Type b} (M : MixedBlocks Z) (F : Family B x y)

/-- Endoscopic transfer of the standard character minus the diagonal term.
The matching on the right is taken at the Arthur shift. -/
structure Comparison where
  same : (B.P z).group = (B.P y).group
  erase : A (B.P y).I →+ A (B.P x).I
  correct : A (B.P y).I → A (B.P z).I
  generator : Z → ℕ+ → A (B.P z).I
  at_zero : correct 0 = M.correctionElement generator
  even : B.C.kind (B.P y).group = .evenO → B.S.TwistComparison (B.packet x) (B.packet y) F.character
  evenDiag : B.C.kind (B.P y).group = .evenO →
    B.S.TwistComparison (B.packet z) (B.packet y) (diagonal y z same)
  det : ∀ s, (B.P x).family.det (erase s) = (B.P y).family.det s
  detDiag : ∀ s, (B.P z).family.det (correct s) = (B.P y).family.det s
  matchTests : ∀ s f, B.S.Support (B.P y) s f →
    ∃ (n : ℕ) (t : Fin n → B.S.Test (B.P y).group)
      (h : Fin n → (D.E y (s + (B.P y).sArthur)).Tests),
      (∀ π, B.S.theta (B.P y).group π f = ∑ j, B.S.theta (B.P y).group π (t j)) ∧
      (∀ j, B.S.Support (B.P y) (s + (B.P y).sArthur) (t j) ∧
        (D.E y (s + (B.P y).sArthur)).Matches (t j) (h j)) ∧
      B.S.weightedValue (B.packet x) F.character ((B.P x).family.centralRelations.mkQ (erase s)) f -
        B.S.weightedValue (B.packet z) (diagonal y z same)
          ((B.P z).family.centralRelations.mkQ (correct s)) f =
        (↑(B.C.kind (B.P y).group).index : ℂ) *
          ∑ j, (D.E y (s + (B.P y).sArthur)).value (h j)
end MixedHead

/-- Integer transfer in Lemma 7.6.1 and the pairing on the Langlands quotients. -/
def MixedHeadStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B)
    (x y z : Key K) {Z : Type b} (M : MixedBlocks Z) (F : MixedHead.Family B x y)
    (T : MixedHead.Comparison x y z D M F),
    B.TemperedMembers z → B.Paired z → B.Independent y → D.ECR2 y →
    (∃ sign : (B.packet z).Occ → ℤ,
      (∀ j, (sign j : ℂ) = B.sign z j (M.correctionElement T.generator)) ∧
      (∑ j, (F.standard j).factors) =
        (∑ j, Finsupp.single ((B.packet y).label j).val (1 : ℤ)) +
        ∑ j, Finsupp.single (MixedHead.identify y z T.same ((B.packet z).label j)).val (sign j)) ∧
    ∀ j, (B.packet y).multiplicity (F.quotient j) = 1 ∧
      ∃ k, (B.packet y).label k = F.quotient j ∧ ∀ s, B.sign y k s = B.sign x j (T.erase s)

end Langlands.Endoscopy.CoTempered
