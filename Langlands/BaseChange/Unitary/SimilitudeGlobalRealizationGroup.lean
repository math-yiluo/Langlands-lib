import Langlands.GroupScheme.Torus.WeilRestrictionBaseChange
import Langlands.Shimura.Unitary.GroupSchemeBaseChange
import Langlands.Shimura.Unitary.InvolutionBaseChangeTower

/-!
# Base change of the similitude group scheme

Tensor reassociation identifies the two similitude equations on every test scheme
over the new base. The natural point comparison induces the group-scheme isomorphism.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

open Langlands.GroupScheme Langlands.Shimura
open AlgebraInvolution

variable {k L B κ : Type} [CommRing k] [CommRing L] [Ring B] [Fintype κ]
  [Algebra k L] [Algebra k B] (b : Module.Basis κ k B) (s : AlgebraInvolution k B)

local notation "f" => Spec.algebraMap k L
local notation "R" T => WeilGm.restrictedSections (CommRingCat.of k) (CommRingCat.of L) T
local notation "S" => Spec (CommRingCat.of L)

private local instance restrictedAlgebra (T : Over S) : Algebra L (R T) :=
  WeilGm.restrictedSectionsAlgebra (CommRingCat.of k) (CommRingCat.of L) T

private local instance restrictedTower (T : Over S) : IsScalarTower k L (R T) :=
  WeilGm.restrictedSectionsScalarTower (CommRingCat.of k) (CommRingCat.of L) T

private def similitudeBaseChangePoints (T : Over S) :
    (T ⟶ ((GroupScheme.baseChange f).obj (SchemeModel.groupScheme b s)).X) ≃*
      ((s.baseChange L).baseChange ((algΓ (CommRingCat.of L)).obj T).unop).similitudes :=
  (SchemeModel.baseChangedPointsEquiv b s f T).trans (baseChangeTowerSimilitudes L (R T) s)

set_option backward.isDefEq.respectTransparency false in
private theorem similitudeBaseChangePoints_natural {T T' : Over S} (a : T' ⟶ T)
    (x : T ⟶ ((GroupScheme.baseChange f).obj (SchemeModel.groupScheme b s)).X) :
    similitudeBaseChangePoints b s T' (a ≫ x) =
      (s.baseChange L).baseChangeMap ((algΓ (CommRingCat.of L)).map a).unop
        (similitudeBaseChangePoints b s T x) := by
  change baseChangeTowerSimilitudes L (R T') s
      (SchemeModel.baseChangedPointsEquiv b s f T' (a ≫ x)) = _
  rw [SchemeModel.baseChangedPointsEquiv_naturality]
  let aL : (R T) →ₐ[L] (R T') := ((algΓ (CommRingCat.of L)).map a).unop.hom
  have ha : ((algΓ (CommRingCat.of k)).map ((Over.map f).map a)).unop =
      CommAlgCat.ofHom (aL.restrictScalars k) :=
    CommAlgCat.hom_ext (AlgHom.ext (fun _ => rfl))
  rw [ha]
  exact baseChangeTowerSimilitudes_naturality s aL
    (SchemeModel.baseChangedPointsEquiv b s f T x)

/-- Scalar extension of the similitude group scheme uses the extended basis and involution. -/
def similitudeBaseChangeIso :
    (GroupScheme.baseChange f).obj (SchemeModel.groupScheme b s) ≅
      SchemeModel.groupScheme (b.baseChange L) (s.baseChange L) :=
  GroupScheme.isoOfPointModels
    (fun T : Over S => ((s.baseChange L).baseChange ((algΓ (CommRingCat.of L)).obj T).unop).similitudes)
    (fun a => (s.baseChange L).baseChangeMap ((algΓ (CommRingCat.of L)).map a).unop)
    (similitudeBaseChangePoints b s) (SchemeModel.pointsEquiv (b.baseChange L) (s.baseChange L))
    (fun a x => similitudeBaseChangePoints_natural b s a x)
    (fun a y => SchemeModel.pointsEquiv_naturality (b.baseChange L) (s.baseChange L) a y)

end Langlands.BaseChange.Unitary
