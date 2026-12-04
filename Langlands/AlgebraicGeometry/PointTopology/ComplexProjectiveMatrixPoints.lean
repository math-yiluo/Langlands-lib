import Langlands.AlgebraicGeometry.PointTopology.ProjectiveRankOneMatrices
import Langlands.AlgebraicGeometry.PointTopology.ProjectiveVectorPoints
import Langlands.AlgebraicGeometry.PointTopology.NormedProjectiveCompactnessProof
import Langlands.AlgebraicGeometry.PointTopology.SchemeHausdorffProofs
import Langlands.AlgebraicGeometry.ProjectiveSpace.Structure

/-! # The rank-one matrix model of actual complex projective points -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open MvPolynomial HomogeneousLocalization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.AlgebraicGeometry.PointTopology

open Langlands.AlgebraicGeometry.ProjectiveSpace

variable (n : ℕ)

local notation "V" => Fin (n + 1)
local notation "P" => Over.mk (projectiveSpaceToSpec ℂ n)
local notation "Points" => RingPoint ℂ P ℂ
local notation "Mat" => Matrix V V ℂ
local notation "A" j => Away (MvPolynomial.homogeneousSubmodule V ℂ) (MvPolynomial.X j)

attribute [local instance] MvPolynomial.gradedAlgebra

local instance (j : V) : Algebra ℂ (A j) := _root_.AlgebraicGeometry.ProjSpace.algebraAway ℂ n j

/-- The projective point's Hermitian projection matrix is independent of its normalized
chart coordinates. -/
def complexProjectiveMatrix (p : Points) : Mat :=
  normalizedOuterProduct (relativeProjectiveCoordinates n p)

@[simp] theorem complexProjectiveMatrix_vectorPoint (z : V → ℂ) (hz : z ≠ 0) :
    complexProjectiveMatrix n (vectorProjectivePoint n z hz) = normalizedOuterProduct z := by
  obtain ⟨a, ha, he⟩ := (hasCoordinates_vectorProjectivePoint n z hz).exists_eq_smul
    (hasCoordinates_relativeProjectiveCoordinates n (vectorProjectivePoint n z hz))
  unfold complexProjectiveMatrix
  rw [he, normalizedOuterProduct_smul hz ha]

private theorem vectorProjectivePoint_chartCoordinates (j : V) (x : AlgPoint ℂ (A j) ℂ) :
    vectorProjectivePoint n (chartCoordinates n j x.toAlgHom)
      (chartCoordinates_ne_zero n j x.toAlgHom) = relativeChartPoint ℂ n j x := by
  have hj : chartCoordinates n j x.toAlgHom j ≠ 0 := by simp
  apply RingPoint.ext
  rw [vectorProjectivePoint_left, vectorSchemePoint_eq_chartPoint n _ _ j hj, relativeChartPoint_left]
  congr 1
  apply AlgHom.ext_of_adjoin_eq_top (s := Set.range (_root_.AlgebraicGeometry.ProjSpace.ratio ℂ n j))
    (_root_.AlgebraicGeometry.ProjSpace.adjoin_range_ratio ℂ n j)
  rintro _ ⟨i, rfl⟩
  rw [coordinateChartMap_ratio, chartCoordinates_self, div_one]
  rfl

/-- In a given chart the matrix is computed directly from the chart's evaluated ratios. -/
@[simp] theorem complexProjectiveMatrix_chartPoint (j : V) (x : AlgPoint ℂ (A j) ℂ) :
    complexProjectiveMatrix n (relativeChartPoint ℂ n j x) =
      normalizedOuterProduct (chartCoordinates n j x.toAlgHom) := by
  rw [← vectorProjectivePoint_chartCoordinates n j x, complexProjectiveMatrix_vectorPoint]

/-- The matrix map is continuous for the Library's scheme point topology. -/
theorem continuous_complexProjectiveMatrix :
    Continuous[schemePointTopology ℂ P ℂ, inferInstance] (complexProjectiveMatrix n) := by
  let _ : TopologicalSpace Points := schemePointTopology ℂ P ℂ
  have : IsSeparated (P).hom := inferInstanceAs (IsSeparated (projectiveSpaceToSpec ℂ n))
  have : T2Space Points := t2Space_schemePointTopology ℂ ℂ P
  rw [continuous_iff_isClosed]
  intro s hs
  have hchart (j : V) : Continuous (fun x : AlgPoint ℂ (A j) ℂ =>
      normalizedOuterProduct (chartCoordinates n j x.toAlgHom)) := by
    have hc : Continuous (fun x : AlgPoint ℂ (A j) ℂ => chartCoordinates n j x.toAlgHom) :=
      continuous_pi fun i => AlgPoint.continuous_eval
        (_root_.AlgebraicGeometry.ProjSpace.ratio ℂ n j i)
    exact continuous_normalizedOuterProduct.comp (hc.subtype_mk
      (fun x => chartCoordinates_ne_zero n j x.toAlgHom))
  let C (j : V) : Set (AlgPoint ℂ (A j) ℂ) := boundedChart ℂ n j ∩
    (fun x => normalizedOuterProduct (chartCoordinates n j x.toAlgHom)) ⁻¹' s
  have he : complexProjectiveMatrix n ⁻¹' s = ⋃ j, relativeChartPoint ℂ n j '' C j := by
    ext p
    constructor
    · intro hp
      obtain ⟨j, x, hx, rfl⟩ := exists_mem_boundedChartImage ℂ n p
      refine Set.mem_iUnion.mpr ⟨j, x, ⟨hx, ?_⟩, rfl⟩
      simpa only [Set.mem_preimage, complexProjectiveMatrix_chartPoint] using hp
    · intro hp
      obtain ⟨j, x, ⟨_, hx⟩, rfl⟩ := Set.mem_iUnion.mp hp
      simpa only [Set.mem_preimage, complexProjectiveMatrix_chartPoint] using hx
  rw [he]
  refine isClosed_iUnion_of_finite fun j => ?_
  exact (((isCompact_boundedChart ℂ n j).inter_right (hs.preimage (hchart j))).image
    (continuous_relativeChartPoint ℂ n j)).isClosed

/-- The complex projective points with their scheme point topology are homeomorphic to
trace-one Hermitian matrices with vanishing two-by-two minors. -/
def complexProjectiveMatrixHomeomorph :
    @Homeomorph Points {M : Mat // IsRankOneProjection M} (schemePointTopology ℂ P ℂ) _ := by
  letI : TopologicalSpace Points := schemePointTopology ℂ P ℂ
  letI : CompactSpace Points := normedProjectivePointCompactness_proof ℂ n
  let f (p : Points) : {M : Mat // IsRankOneProjection M} :=
    ⟨complexProjectiveMatrix n p,
      isRankOneProjection_normalizedOuterProduct (relativeProjectiveCoordinates_ne_zero n p)⟩
  have hf : Continuous f := (continuous_complexProjectiveMatrix n).subtype_mk _
  have hinj : Function.Injective f := by
    intro x y he
    have hm : normalizedOuterProduct (relativeProjectiveCoordinates n x) =
        normalizedOuterProduct (relativeProjectiveCoordinates n y) := congrArg Subtype.val he
    obtain ⟨a, ha, hcoords⟩ := exists_smul_of_normalizedOuterProduct_eq
      (relativeProjectiveCoordinates_ne_zero n x) (relativeProjectiveCoordinates_ne_zero n y) hm
    have hv := vectorProjectivePoint_smul n (relativeProjectiveCoordinates n x)
      (relativeProjectiveCoordinates_ne_zero n x) ha
    have hy : vectorProjectivePoint n (a • relativeProjectiveCoordinates n x)
        (fun h => relativeProjectiveCoordinates_ne_zero n x
          ((smul_eq_zero.mp h).resolve_left ha)) = y := by
      have h := vectorProjectivePoint_relativeProjectiveCoordinates n y
      revert h
      generalize relativeProjectiveCoordinates_ne_zero n y = hy0
      revert hy0
      rw [hcoords]
      intro _ h
      exact h
    rw [← hy, hv, vectorProjectivePoint_relativeProjectiveCoordinates]
  have hsurj : Function.Surjective f := by
    intro M
    obtain ⟨z, hz, he⟩ := M.2.exists_normalizedOuterProduct
    refine ⟨vectorProjectivePoint n z hz, Subtype.ext ?_⟩
    change complexProjectiveMatrix n (vectorProjectivePoint n z hz) = M.1
    rwa [complexProjectiveMatrix_vectorPoint]
  exact (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hf hf.isClosedMap

end Langlands.AlgebraicGeometry.PointTopology
