import Langlands.Geometry.Building.TorusFiltration.InducedDepthMoyPrasad
import Langlands.Geometry.Building.TorusFiltration.MoyPrasad
import Langlands.Geometry.Building.TorusFiltration.WeaklyInducedProof

/-! # The minimal congruent Moy–Prasad comparison in an induced Weil presentation

Let `W` be the multiplicative Weil restriction of a finite product `B = ∏ᵢ Eᵢ` of finite
separable extensions of the maximal unramified field `K` of a nonarchimedean local field `F`,
inside the separable closure of `F`, and suppose `W` is an induced torus. At positive depth
`r` the integral points and the Lie lattice of the coefficient model `depthModel F E r` are the
minimal congruent points `T(K)_r` and the Lie lattice `t(K)_r` of `W`. Transporting
`depthModelMoyPrasadEquiv` along these equalities gives the isomorphism
`T(K)_r / T(K)_s ≅ t(K)_r / t(K)_s` for `0 < r ≤ s ≤ 2r`, which sends the class of a point to
the class of the tangent vector whose coordinates are the coefficients of the point minus one.

This is the induced-torus case of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*,
Proposition B.6.9, for the minimal congruent filtration, which agrees with the standard
filtration on induced tori (Corollary B.10.13). -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.BruhatTits.IntegralModels Langlands.GroupScheme
open Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4000

namespace Langlands.Geometry.Building

/-- The minimal congruent and standard point filtrations of an induced torus agree at every
depth (the induced case of KP Corollary B.10.13). This is
`minimalCongruentPoints_eq_localTorusFiltration_of_induced`. -/
theorem points_eq_standard_of_induced (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (S : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffine S.X.left]
    (hS : IsInducedTorus S) (r : ℝ≥0) :
    minimalCongruentPoints F S hS.isTorus r = localTorusFiltration F S hS.isTorus r :=
  minimalCongruentPoints_eq_localTorusFiltration_of_induced F S hS r

/-- Equal numerators and equal denominators give isomorphic quotients of a commutative group. -/
private def pointQuotientCongr {G : Type u} [Group G] [IsMulCommutative G]
    {P P' Q Q' : Subgroup G} (hP : P = P') (hQ : Q = Q') :
    (P ⧸ Q.subgroupOf P) ≃* (P' ⧸ Q'.subgroupOf P') :=
  QuotientGroup.congr _ _ (MulEquiv.subgroupCongr hP) (by
    subst P'
    subst Q'
    exact Subgroup.map_id _)

/-- Equal numerators and equal denominators give isomorphic quotient modules. -/
private def lieQuotientCongr {O V : Type u} [Ring O] [AddCommGroup V] [Module O V]
    {L L' N N' : Submodule O V} (hL : L = L') (hN : N = N') :
    (L ⧸ N.comap L.subtype) ≃ₗ[O] (L' ⧸ N'.comap L'.subtype) :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq L L' hL) (by
    subst L'
    subst N'
    exact Submodule.map_id _)

private theorem lieQuotientCongr_mk {O V : Type u} [Ring O] [AddCommGroup V] [Module O V]
    {L L' N N' : Submodule O V} (hL : L = L') (hN : N = N') (X : L) :
    lieQuotientCongr hL hN (Submodule.Quotient.mk X) =
      Submodule.Quotient.mk (LinearEquiv.ofEq L L' hL X) := rfl

namespace InducedTorusShallow

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F

variable {I : Type u} [Fintype I]
  (E : I → IntermediateField (inertiaFixedField F) (SeparableClosure F))
  [∀ i, FiniteDimensional (inertiaFixedField F) (E i)]

local notation "B" => (∀ i, E i)

private local instance factorAlgebra : ∀ i, Algebra K (E i) :=
  fun i => (E i).toSubalgebra.algebra
private local instance factorModule : ∀ i, Module K (E i) := fun i =>
  @Algebra.toModule _ _ _ _ (factorAlgebra F E i)
private local instance factorSMul : ∀ i, SMul K (E i) :=
  fun i => (factorAlgebra F E i).toSMul
private local instance coefficientAlgebra : Algebra K B := Pi.algebra _ _
private local instance coefficientModule : Module K B := @Algebra.toModule _ _ _ _
  (coefficientAlgebra F E)
private local instance coefficientSMul : SMul K B := (coefficientAlgebra F E).toSMul
private local instance coefficientFinite : Module.Finite K B := Module.Finite.pi
private local instance coefficientProjective : Module.Projective K B :=
  Module.Projective.of_basis (Module.Basis.ofVectorSpace K B)

local notation "W" => WeilGm.commGroupScheme (CommRingCat.of K) B

private local instance coefficientTorusAffine : IsAffine (W).X.left := by
  change IsAffine (Spec _)
  infer_instance

private local instance coefficientPointsComm : IsMulCommutative (rationalPoints (W).toGrp) :=
  (isCommMonObj_iff_isMulCommutative _).mp (WeilGm.isCommMonObj (CommRingCat.of K) B) _

open Langlands.BruhatTits.IntegralModels.InducedTorusShallow

variable (hW : IsInducedTorus
  (WeilGm.commGroupScheme (CommRingCat.of (inertiaFixedField F)) (∀ i, E i)))

/-- At positive depth the integral points of the coefficient model `depthModel F E r` of the
induced Weil restriction are its minimal congruent points `T(K)_r`. -/
theorem depthModel_integralPoints_eq_minimalCongruent {r : ℝ≥0} (hr : 0 < r) :
    (depthModel F E r).integralPoints = minimalCongruentPoints F W hW.isTorus r := by
  calc
    _ = localGeometricCharacterCongruence F W r := depthModel_integralPoints_positive F E r hr
    _ = localTorusFiltration F W hW.isTorus r :=
      (localTorusFiltration_eq_geometric_of_induced F W hW hr).symm
    _ = _ := (points_eq_standard_of_induced F W hW r).symm

/-- At positive depth the Lie lattice of the coefficient model `depthModel F E r` is the Lie
lattice `t(K)_r` of the induced Weil restriction: the model is smooth with integral points
`T(K)_r` (KP Corollary 2.10.11). -/
theorem depthModel_lieLattice_eq_minimalCongruent {r : ℝ≥0} (hr : 0 < r) :
    (depthModel F E r).lieLattice = minimalCongruentLie F W hW.isTorus r :=
  lieLattice_eq_minimalCongruentLie F W hW.isTorus r (depthModel_smooth F E r)
    (depthModel_integralPoints_eq_minimalCongruent F E hW hr)

local notation "hpts" => depthModel_integralPoints_eq_minimalCongruent F E hW
local notation "hlie" => depthModel_lieLattice_eq_minimalCongruent F E hW

/-- The Moy–Prasad isomorphism `T(K)_r / T(K)_s ≅ t(K)_r / t(K)_s` of the induced Weil
restriction, for `0 < r ≤ s ≤ 2r`: `depthModelMoyPrasadEquiv` transported along the equalities
of the integral points and Lie lattices of the coefficient models at depths `r` and `s` with the
minimal congruent points and Lie lattices (KP Proposition B.6.9, induced case). -/
def minimalCongruentMoyPrasadOfWeil (r s : ℝ≥0) (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r) :
    minimalCongruentQuotient F W hW.isTorus r s ≃*
      Multiplicative (minimalCongruentLieQuotient F W hW.isTorus r s) :=
  ((pointQuotientCongr (hpts hr).symm (hpts (hr.trans_le hrs)).symm).trans
    (depthModelMoyPrasadEquiv F E r s hr hs)).trans
      (lieQuotientCongr (hlie hr) (hlie (hr.trans_le hrs))).toAddEquiv.toMultiplicative

/-- The element of `t(K)_r` attached to a point of `T(K)_r` of the induced Weil restriction:
`depthModelDifference`, the tangent vector whose coordinates are the coefficients of the point
minus one. -/
def minimalCongruentWeilDifference (r : ℝ≥0) (hr : 0 < r)
    (g : minimalCongruentPoints F W hW.isTorus r) : minimalCongruentLie F W hW.isTorus r :=
  LinearEquiv.ofEq _ _ (hlie hr)
    (depthModelDifference F E r (MulEquiv.subgroupCongr (hpts hr).symm g))

/-- The Lie coordinates of `minimalCongruentWeilDifference` are the coefficients of the point
minus one. -/
theorem minimalCongruentWeilDifference_coordinate (r : ℝ≥0) (hr : 0 < r)
    (g : minimalCongruentPoints F W hW.isTorus r) :
    depthLieCoordinates F E (minimalCongruentWeilDifference F E hW r hr g).val =
      (WeilGm.rationalUnitsEquiv K B g.val : B) - 1 :=
  depthModelDifference_coordinate F E r (MulEquiv.subgroupCongr (hpts hr).symm g)

/-- On a representative, `minimalCongruentMoyPrasadOfWeil` is the class of
`minimalCongruentWeilDifference`. -/
theorem minimalCongruentMoyPrasadOfWeil_mk (r s : ℝ≥0) (hr : 0 < r) (hrs : r ≤ s)
    (hs : s ≤ 2 * r) (g : minimalCongruentPoints F W hW.isTorus r) :
    minimalCongruentMoyPrasadOfWeil F E hW r s hr hrs hs (QuotientGroup.mk g) =
      Multiplicative.ofAdd
        (Submodule.Quotient.mk (minimalCongruentWeilDifference F E hW r hr g)) := by
  let p := MulEquiv.subgroupCongr (hpts hr).symm g
  let e := lieQuotientCongr (hlie hr) (hlie (hr.trans_le hrs))
  change e.toAddEquiv.toMultiplicative
    (depthModelMoyPrasadEquiv F E r s hr hs (QuotientGroup.mk p)) = _
  have h := depthModelMoyPrasadEquiv_mk F E r s hr hs p
  refine (congrArg e.toAddEquiv.toMultiplicative h).trans ?_
  exact congrArg Multiplicative.ofAdd
    (lieQuotientCongr_mk (hlie hr) (hlie (hr.trans_le hrs)) (depthModelDifference F E r p))

end InducedTorusShallow
end Langlands.Geometry.Building
