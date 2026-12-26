import Langlands.Endoscopy.CoTempered.RetainedLevi
import Langlands.Endoscopy.CoTempered.MixedHead

/-! # Occurrences in the two extensions of the tempered remainder -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Packet
open scoped Classical
universe u v w i
namespace MixedHead
variable {C : ECR.Catalog.{u,v,w}} (X Y : ECR.Parameter.{u,v,w,i} C)
    {J : Type} [Fintype J] (S : J → C.Block)

/-- Append good occurrences to the base, keeping both halves of any other-type
summands in the total multiset. -/
structure Places where
  idx : X.I ⊕ J ≃ Y.I
  old : ∀ j, Y.block (idx (.inl j)) = X.block j
  new : ∀ j, Y.block (idx (.inr j)) = S j
  total : Y.blocks = X.blocks + Finset.univ.val.map S

namespace Places
variable {X Y S} (P : Places X Y S)

def keep (j : X.I) : Y.I := P.idx (.inl j)

def added (j : J) : Y.I := P.idx (.inr j)

/-- Restrict the signs to the old occurrences. -/
def erase : A Y.I →+ A X.I where
  toFun s j := s (P.keep j)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The new occurrences carry a common sign in the diagonal comparison. -/
def Laws : Prop :=
  (∀ j, P.erase (e (P.keep j)) = e j) ∧ (∀ j, P.erase (e (P.added j)) = 0) ∧
  ((∀ j, C.arthurDim (X.block j) = 1) → (∀ j, Even (C.arthurDim (S j))) →
    Y.sArthur = ∑ j, e (P.added j)) ∧
  ∀ (s : A Y.I) (a : ZMod 2), (∀ j, s (P.added j) = a) →
    Y.family.det s = X.family.det (P.erase s) + a * (C.dimension (Finset.univ.val.map S) : ZMod 2) ∧
    Y.minus s = X.minus (P.erase s) + (if a = 0 then 0 else Finset.univ.val.map S) ∧
    Y.plus s = X.plus (P.erase s) + (if a = 0 then Finset.univ.val.map S else 0)

end Places
end MixedHead
open MixedHead

/-- Construct the occurrence equivalence over a common good-type test and
compute the determinant and both endoscopic factors for every such placement. -/
def MixedHeadPlacesStatement : Prop :=
  ∀ {C : ECR.Catalog.{u,v,w}} (X Y : ECR.Parameter.{u,v,w,i} C)
    {J : Type} [Fintype J] (S : J → C.Block),
    ((∀ b, C.goodType Y.group b ↔ C.goodType X.group b) →
      (∀ j, C.goodType Y.group (S j)) → Y.blocks = X.blocks + Finset.univ.val.map S →
      Nonempty (Places X Y S)) ∧ ∀ P : Places X Y S, P.Laws

#check MixedHeadPlacesStatement
end Langlands.Endoscopy.CoTempered
