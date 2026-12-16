import Langlands.GroupScheme.TorsorProduct
import Langlands.GroupScheme.TorsorTwistPullback
import Langlands.GroupScheme.TorsorChangeGroup

/-! # Contracted products under pullback and transport of the group -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.FppfTorsor.ContractedProduct

open TwistBaseChange

variable {S T : Scheme.{u}} {H K : GroupScheme S}
  {P R : FppfTorsor H} (D : ContractedProduct P R)

private lemma pullback_left (b : T ⟶ S) {W : Over T} (h : W ⟶ ((baseChange b).obj H).X)
    (p : W ⟶ (Over.pullback b).obj P.X) (r : W ⟶ (Over.pullback b).obj R.X) :
    letI := TwistBaseChange.action b H P.X
    letI := TwistBaseChange.action b H D.Q.X
    lift (h • p) r ≫ binary b D.q = h • (lift p r ≫ binary b D.q) := by
  apply (point b D.Q.X W).injective
  rw [point_binary, point_smul b H P.X, D.smul_left, point_smul b H D.Q.X, point_binary]

private lemma pullback_right (b : T ⟶ S) {W : Over T} (h : W ⟶ ((baseChange b).obj H).X)
    (p : W ⟶ (Over.pullback b).obj P.X) (r : W ⟶ (Over.pullback b).obj R.X) :
    letI := TwistBaseChange.action b H R.X
    letI := TwistBaseChange.action b H D.Q.X
    lift p (h • r) ≫ binary b D.q = h • (lift p r ≫ binary b D.q) := by
  apply (point b D.Q.X W).injective
  rw [point_binary, point_smul b H R.X, D.smul_right, point_smul b H D.Q.X, point_binary]

/-- Base change of a product, with the pulled-back torsor as output. -/
def pullback (b : T ⟶ S) : ContractedProduct (P.pullback b) (R.pullback b) where
  Q := D.Q.pullback b
  q := binary b D.q
  smul_left := D.pullback_left b
  smul_right := D.pullback_right b
  isIso_pair := TwistBaseChange.isIso_pair b D.q D.isIso_pair

/-- Transport both factors and the output along an isomorphism of groups. -/
def changeGroup (e : H ≅ K) : ContractedProduct (P.changeGroup e) (R.changeGroup e) where
  Q := D.Q.changeGroup e
  q := D.q
  smul_left := by
    intro W h p r
    rw [changeGroup_smul, changeGroup_smul]
    exact D.smul_left _ _ _
  smul_right := by
    intro W h p r
    rw [changeGroup_smul, changeGroup_smul]
    exact D.smul_right _ _ _
  isIso_pair := D.isIso_pair

end Langlands.GroupScheme.FppfTorsor.ContractedProduct
