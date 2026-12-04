import Langlands.AlgebraicGeometry.ProjectiveSpace.BoundedCharts
import Langlands.AlgebraicGeometry.ProjectiveSpace.CoordinateLineRestriction
import Langlands.AlgebraicGeometry.ProjectiveSpace.RationalPointZeros

/-! # Vector representatives of actual projective points -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MvPolynomial
open AlgebraicGeometry.Proj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Langlands.AlgebraicGeometry.ProjectiveSpace

open Langlands.AlgebraicGeometry.PointTopology GlobalCoordinates

variable {K : Type u} [Field K] (n : ℕ)

local notation "P" => Over.mk (projectiveSpaceToSpec K n)
local notation "gr" => projectiveSpaceGrading K n
local notation "Coord" => (Fin (n + 1) → K)
local notation "ψ" => (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom

local instance (j : Fin (n + 1)) :
    Algebra K (HomogeneousLocalization.Away gr (MvPolynomial.X j)) :=
  _root_.AlgebraicGeometry.ProjSpace.algebraAway K n j

/-- The projective scheme point of a nonzero homogeneous vector, using its evaluations in
all homogeneous degrees. -/
def vectorSchemePoint (z : Coord) (hz : z ≠ 0) :
    Spec (CommRingCat.of K) ⟶ ProjectiveSpace K n :=
  Proj.fromOfGlobalSections gr ((ψ).comp (MvPolynomial.eval z))
    (irrelevant_map_eval_eq_top ψ hz)

/-- The evaluated map lies in every chart whose coordinate is nonzero, with the
usual evaluation of coordinate ratios. -/
theorem vectorSchemePoint_eq_chartPoint (z : Coord) (hz : z ≠ 0) (j : Fin (n + 1))
    (hj : z j ≠ 0) : vectorSchemePoint n z hz = chartPoint n j (coordinateChartMap n z j hj) := by
  have hu : IsUnit (MvPolynomial.eval z (MvPolynomial.X j)) := by
    simpa only [MvPolynomial.eval_X] using (isUnit_iff_ne_zero.mpr hj)
  unfold vectorSchemePoint chartPoint
  rw [fromOfGlobalSections_eq_unitChart n _ _ Nat.one_pos
    (MvPolynomial.X j) (projectiveSpace_X_mem K n j) (hu.map ψ),
    unitChartRingMap_target_comp n _ ψ _ hu]
  change (Spec (CommRingCat.of K)).toSpecΓ ≫
    Spec.map ((CommRingCat.ofHom (coordinateChartMap n z j hj).toRingHom) ≫
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv) ≫ _ = _
  rw [Spec.map_comp, ← Category.assoc, ← Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.id_comp]
  rfl

/-- The nonzero vector as a relative point of projective space over the coefficient field. -/
def vectorProjectivePoint (z : Coord) (hz : z ≠ 0) : RingPoint K P K :=
  Over.homMk (vectorSchemePoint n z hz) (by
    obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
      by_contra! h
      exact hz (funext h)
    change vectorSchemePoint n z hz ≫ projectiveSpaceToSpec K n =
      Spec.map (CommRingCat.ofHom (algebraMap K K))
    rw [vectorSchemePoint_eq_chartPoint n z hz j hj, chartPoint_comp_toSpec]
    simp)

@[simp] theorem vectorProjectivePoint_left (z : Coord) (hz : z ≠ 0) :
    (vectorProjectivePoint n z hz).left = vectorSchemePoint n z hz := rfl

/-- The vector gives the homogeneous evaluations of its relative point. -/
theorem hasCoordinates_vectorProjectivePoint (z : Coord) (hz : z ≠ 0) :
    HasCoordinates ((vectorProjectivePoint n z hz).left (IsLocalRing.closedPoint K)) z :=
  hasCoordinates_fromOfGlobalSections ψ z (irrelevant_map_eval_eq_top ψ hz)

private theorem projectivePoint_left_comp (p : RingPoint K P K) :
    p.left ≫ projectiveSpaceToSpec K n = 𝟙 (Spec (CommRingCat.of K)) := by
  have h : p.left ≫ projectiveSpaceToSpec K n =
      Spec.map (CommRingCat.ofHom (algebraMap K K)) := Over.w p
  simpa using h

/-- Chosen affine-chart coordinates of the relative point, normalized at a
nonzero coordinate. -/
def relativeProjectiveCoordinates (p : RingPoint K P K) : Coord :=
  pointCoordinates n p.left (projectivePoint_left_comp n p)

/-- The chosen coordinates of a relative point are not all zero. -/
theorem relativeProjectiveCoordinates_ne_zero (p : RingPoint K P K) :
    relativeProjectiveCoordinates n p ≠ 0 := pointCoordinates_ne_zero n p.left _

@[simp] theorem vectorProjectivePoint_relativeProjectiveCoordinates (p : RingPoint K P K) :
    vectorProjectivePoint n (relativeProjectiveCoordinates n p)
      (relativeProjectiveCoordinates_ne_zero n p) = p := by
  apply RingPoint.ext
  let j := pointChartIndex n p.left (projectivePoint_left_comp n p)
  have hj : relativeProjectiveCoordinates n p j ≠ 0 := by simp [relativeProjectiveCoordinates, j]
  exact (vectorSchemePoint_eq_chartPoint n _ (relativeProjectiveCoordinates_ne_zero n p) j hj).trans
    (chartPoint_coordinateChartMap n p.left (projectivePoint_left_comp n p) j hj)

/-- The coordinates of an arbitrary relative point give all homogeneous evaluations. -/
theorem hasCoordinates_relativeProjectiveCoordinates (p : RingPoint K P K) :
    HasCoordinates (p.left (IsLocalRing.closedPoint K)) (relativeProjectiveCoordinates n p) := by
  simpa only [vectorProjectivePoint_relativeProjectiveCoordinates] using
    hasCoordinates_vectorProjectivePoint n (relativeProjectiveCoordinates n p)
      (relativeProjectiveCoordinates_ne_zero n p)

/-- Rescaling a vector by a nonzero scalar preserves the actual relative projective point. -/
theorem vectorProjectivePoint_smul (z : Coord) (hz : z ≠ 0) {a : K} (ha : a ≠ 0) :
    vectorProjectivePoint n (a • z) (fun h => hz ((smul_eq_zero.mp h).resolve_left ha)) =
      vectorProjectivePoint n z hz := by
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  have haj : (a • z) j ≠ 0 := mul_ne_zero ha hj
  apply RingPoint.ext
  simp only [vectorProjectivePoint_left, vectorSchemePoint_eq_chartPoint n _ _ j haj,
    vectorSchemePoint_eq_chartPoint n z hz j hj]
  congr 1
  apply AlgHom.ext_of_adjoin_eq_top (s := Set.range (_root_.AlgebraicGeometry.ProjSpace.ratio K n j))
    (_root_.AlgebraicGeometry.ProjSpace.adjoin_range_ratio K n j)
  rintro _ ⟨i, rfl⟩
  simp only [coordinateChartMap_ratio, Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ ha

end Langlands.AlgebraicGeometry.ProjectiveSpace
