import Langlands.Endoscopy.CoTempered.MixedHead
import Langlands.Endoscopy.CoTempered.MixedHeadMaps
import Langlands.Endoscopy.CoTempered.MixedHeadTransfer
import Langlands.Endoscopy.ECR.ParabolicDescent

/-! # Test descent for the mixed standard character in AGIKMS §7.6 -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR Parabolic HarmonicAnalysis
open scoped Classical
universe u v w i g r o a b l
namespace MixedHead
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B)
    {x y z : Key K} {F : Family B x y} {A₀ : Multiset B.C.Block}
    {T : GeneralLinearData.{u,v,w,l} B.C A₀}
    (J : Induction T B.S (B.P x) (B.P y) F.character)
    (same : (B.P z).group = (B.P y).group)

/-- A matching tensor for the mixed and diagonal parameters, and an expansion
of the contracted test into matching tensors for the tempered remainder. -/
structure DescentPiece (v : A (B.P x).I) (s : A (B.P y).I) (c : A (B.P z).I)
    (n : Bool) (t : B.S.Test (B.P y).group) where
  h : (D.E y s).Tests
  k : (D.E z c).Tests
  mix : (D.E y s).Matches t h
  diag : (D.E z c).Matches (cast (congrArg B.S.Test same.symm) t) k
  P : ProductTests D y z s c n h k
  base : B.S.Test (B.P x).group
  contract : base.val = J.contract t
  len : ℕ
  coeff : Fin len → ℂ
  tests : Fin len → B.S.Test (B.P x).group
  expand : ∀ a, base.val a = ∑ j, coeff j * (tests j).val a
  support : ∀ j, B.S.Support (B.P x) v (tests j)
  pairs : Fin len → (D.E x v).Tests
  matchesBase : ∀ j, (D.E x v).Matches (tests j) (pairs j)
  gl : Fin len → SchwartzBruhat (D.gl (keyAt D x v n)).glGroup.X
  matchesGL : ∀ j, (D.L (keyAt D x v n)).matching (D.L (keyAt D x v n)).principal (gl j)
    (testAt D x v (pairs j) n)
  common : keyAt D x v (!n) = keyAt D y s (!n)
  matchesOther : ∀ j, (D.L (keyAt D y s (!n))).matching (D.L (keyAt D y s (!n))).principal
    P.other (common ▸ testAt D x v (pairs j) (!n))
  trace : P.R.trace P.f = ∑ j, coeff j * (D.L (keyAt D x v n)).extendedTheta (gl j)

variable {Z : Type b} {M : MixedBlocks Z} {b : Z × ℕ+ × ℕ+ → B.C.Block}
    (U : Maps (B.P x) (B.P y) (B.P z) M b)

/-- Decomposition on supported full tests. The changing side is determined by
the new coordinate *after* shifting by the Arthur element. -/
def Descent : Prop :=
  ∀ s f, B.S.Support (B.P y) s f → ∃ (m : ℕ) (t : Fin m → B.S.Test (B.P y).group),
    (∀ π, B.S.theta _ π f = ∑ j, B.S.theta _ π (t j)) ∧
    (∀ j, B.S.Support (B.P y) s (t j)) ∧
    ∀ j, Nonempty (DescentPiece D J same (U.P.erase s) (s + (B.P y).sArthur)
      (U.correct s) (decide (U.side s ≠ 0)) (t j))

/-- Only the principal identities used in the three ordered splittings. -/
def PrincipalRelations : Prop := ∀ s,
  let n := decide (U.side s ≠ 0)
  D.ECR1 (keyAt D x (U.P.erase s) n) ∧ D.ECR1 (keyAt D y (s + (B.P y).sArthur) n) ∧
  D.ECR1 (keyAt D z (U.correct s) n) ∧ D.ECR1 (keyAt D y (s + (B.P y).sArthur) (!n))
end MixedHead

open MixedHead in
/-- Produce the comparison used for the mixed head, retaining the specified
occurrence maps. ECR2 is required only at the two tempered keys. -/
def MixedHeadDescentStatement : Prop :=
  MixedHeadTransferStatement.{u,v,w,i,g,r,o,a} → MixedKernelStatement.{g,r,r} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B)
    {x y z : Key K} {F : Family B x y} {A₀ : Multiset B.C.Block}
    {T : GeneralLinearData.{u,v,w,l} B.C A₀}
    (J : Induction T B.S (B.P x) (B.P y) F.character)
    (same : (B.P z).group = (B.P y).group)
    {Z : Type b} {M : MixedBlocks Z} {b : Z × ℕ+ × ℕ+ → B.C.Block}
    (U : Maps (B.P x) (B.P y) (B.P z) M b), U.Laws →
    B.Presents x → x.G.Tempered x.ψ → B.Presents z → z.G.Tempered z.ψ →
    D.ECR2 x → D.ECR2 z → PrincipalRelations D U → Descent D J same U →
    (B.C.kind (B.P y).group = .evenO → B.S.TwistComparison (B.packet x) (B.packet y) F.character) →
    (B.C.kind (B.P y).group = .evenO → B.S.TwistComparison (B.packet z) (B.packet y)
      (diagonal y z same)) →
    ∃ Q : Comparison x y z D M F, Q.erase = U.P.erase ∧ Q.correct = U.correct ∧
      Q.generator = U.generator

end Langlands.Endoscopy.CoTempered
