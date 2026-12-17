import Langlands.Ngo.Local.TangentTensors
import Langlands.GroupScheme.IntegralModel.NormalizedWeil
import Langlands.GroupScheme.Loop.PicardKernel
import Langlands.CommutativeAlgebra.PowerSeriesIndexProof

/-! # Lie colength of the normalized cameral comparison -/

noncomputable section

universe u v z

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.IntegralModel

namespace Langlands.Ngo.Local

variable {K : Type u} [Field K] {ι : Type v} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  (a : toralInvariants K P →ₐ[K] PowerSeries K)
  [Module.Finite (PowerSeries K) (cameralAlgebra a)]
  {G H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
  [IsAffine G.X.left] [IsAffine H.X.left]
  (j : G.affinePointFunctor ⟶ FixedWeil.pointFunctor (cameralAction a) (characterAction P))
  (d : H.affinePointFunctor ≅ FixedWeil.pointFunctor (normalizedAction a) (characterAction P))

set_option maxHeartbeats 800000 in
/-- On every affine test, the map to the normalized group pulls back the
character values along the normalization. -/
theorem normalization_points (A : CommAlgCat.{u} (CommRingCat.of (PowerSeries K)))
    (p : G.affinePoints A) :
    d.hom.app A (p ≫ (AffinePointComparison.map
      (normalizedComparison (LaurentSeries K) (cameralAction a) (characterAction P) j d)).hom.hom) =
    FixedWeil.coverMapHom (cameralAction a) (normalizedAction a) (characterAction P)
      (normalizationMap a) (normalizedAction_map a) A (j.app A p) := by
  refine Eq.trans (congrArg (fun x => d.hom.app A x)
    (AffinePointComparison.map_points (G := G) (H := H)
      (normalizedComparison (LaurentSeries K) (cameralAction a) (characterAction P) j d) A p)) ?_
  exact ConcreteCategory.congr_hom (d.inv_hom_id_app A)
    (FixedWeil.coverMapHom (cameralAction a) (normalizedAction a) (characterAction P)
      (normalizationMap a) (normalizedAction_map a) A (j.app A p))

variable [Module.Free ℤ X] [Module.Finite ℤ X] [Finite P.weylGroup]
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (hj : FixedWeil.TangentComparison j) (hW : IsUnit (Nat.card P.weylGroup : K))

set_option maxHeartbeats 1000000 in
/-- The Lie cokernel of the normalized comparison is the invariant part of
the tensor of the normalization quotient with the split toral Lie algebra. -/
def lieNormalizationEquiv :=
  let g := AffinePointComparison.map
    (normalizedComparison (LaurentSeries K) (cameralAction a) (characterAction P) j d)
  let e := lieTensorCokernel K P (cameralAction a) (normalizedAction a)
    (normalizationMap a) j hj d.hom (FixedWeil.tangentComparison_of_iso d) g
    (normalizedAction_map a) (normalization_points a j d (FixedWeil.dualTest (PowerSeries K)))
  e.trans (lieDefectEquiv a hW)

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 200000 in
include hj hW in
/-- Colength of the map of Lie modules in terms of the invariant defect. -/
theorem lieColength_eq [Module.Finite K (lieDefect a)] :
    Loop.lieColength (AffinePointComparison.map
      (normalizedComparison (LaurentSeries K) (cameralAction a) (characterAction P) j d)) =
      ↑(lieDefectDimension a) := by
  refine (LinearEquiv.length_eq (R := PowerSeries K) (N := lieDefect a)
    (lieNormalizationEquiv a j d hj hW)).trans ?_
  exact (CommutativeAlgebra.powerSeries_length_eq K (lieDefect a)).symm.trans
    (Module.length_eq_finrank K (lieDefect a))

end Langlands.Ngo.Local
