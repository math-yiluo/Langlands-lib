import Langlands.Analysis.BilinFormOrthogonalCoordinates
import Langlands.Analysis.RankOneNullLaplacian
import Langlands.Representation.Archimedean.HarishChandraFixedSliceForm
import Langlands.Representation.RealReductive.ExponentialChartDifferential
import Langlands.Representation.RealReductive.RealCartanRankOneCoordinates

/-! # The constant quadratic operator on a rank-one exponential slice -/

set_option autoImplicit false

noncomputable section

open Langlands.Analysis Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup
open scoped ContDiff Manifold

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "Fixed(" a ")" => realAdjointFixedSubalgebra I a
local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)

private abbrev fixedTangentModule (a : G) : Submodule ℝ R.lieAlgebra :=
  (Fixed(a)).toSubmodule

local notation "FixedModule(" a ")" => fixedTangentModule R a

/-- In the exponential chart the ambient fixed Lie algebra equals the
real fixed tangent Lie algebra via the chart Lie equivalence. -/
def expChartFixedLieEquiv (a : G) : R.fixedSubalgebra a ≃ₗ⁅ℝ⁆ Fixed(a) where
  toFun X := ⟨R.expChartLieEquiv X, by
    change groupTangentConjugation I a (R.expChartLieEquiv X) - R.expChartLieEquiv X = 0
    exact sub_eq_zero.mpr ((R.groupTangentConjugation_eq_adjoint a X).trans
      (R.mem_fixedSubalgebra.mp X.property))⟩
  invFun X := ⟨R.expChartLieEquiv.symm X, by
    apply R.mem_fixedSubalgebra.mpr
    have h := X.property
    change groupTangentConjugation I a (X : GroupLieAlgebra I G) - (X : GroupLieAlgebra I G) = 0 at h
    exact (R.groupTangentConjugation_eq_adjoint a (X : GroupLieAlgebra I G)).symm.trans
      (sub_eq_zero.mp h)⟩
  left_inv X := Subtype.ext (R.expChartLieEquiv.symm_apply_apply X)
  right_inv X := Subtype.ext (R.expChartLieEquiv.apply_symm_apply X)
  map_add' X Y := Subtype.ext (map_add R.expChartLieEquiv (X : R.lieAlgebra) Y)
  map_smul' c X := Subtype.ext (map_smul R.expChartLieEquiv c (X : R.lieAlgebra))
  map_lie' := by
    intro X Y
    exact Subtype.ext (R.expChartLieEquiv.map_lie (X : R.lieAlgebra) Y)

namespace RealCartanRootTriple

variable {R} {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "e" => (R.expChartFixedLieEquiv (b : G))
local notation "HC" => IsHarishChandraClass (G := G) I
local notation "IsSplit(" a ")" => IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))
local notation "B(" hc ")" => (harishChandraFixedInvariantForm I hc (b : G))
local notation "hB(" hc "," hs ")" => (harishChandraFixedInvariantForm_nondegenerate I hc (b : G) hs)

private def wallForm (a : R.cartanSubgroup h) (hc : HC) :
    LinearMap.BilinForm ℝ (R.fixedSubalgebra (a : G)) :=
  LinearMap.BilinForm.congr (R.expChartFixedLieEquiv (a : G)).toLinearEquiv.symm
    (harishChandraFixedInvariantForm I hc (a : G))

local notation "B₀(" hc ")" => (wallForm b hc)

private theorem wallForm_nondegenerate (hc : HC) (ha : IsSplit((b : G))) :
    (B₀(hc)).Nondegenerate :=
  (hB(hc, ha)).congr (e).toLinearEquiv.symm

private theorem wallForm_isSymm (hc : HC) : (B₀(hc)).IsSymm :=
  ⟨fun X Y => (harishChandraFixedInvariantForm_isSymm I hc (b : G)).eq (e X) (e Y)⟩

private theorem wallForm_lieInvariant (hc : HC) : (B₀(hc)).lieInvariant (R.fixedSubalgebra (b : G)) := by
  intro X Y Z
  change B(hc) (e ⁅X, Y⁆) (e Z) = -B(hc) (e Y) (e ⁅X, Z⁆)
  rw [LieEquiv.map_lie, LieEquiv.map_lie,
    ← harishChandraFixedInvariantForm_apply_lie I hc (b : G) (e Y) (e X) (e Z),
    ← lie_skew (e X) (e Y), map_neg, LinearMap.neg_apply]

/-- Coordinates on the fixed tangent Lie algebra in the exponential chart. -/
def rankOneExponentialSliceCoordinates (hc : HC) (ha : IsSplit((b : G))) :
    (rankOneRootKernel α × (Fin 3 → ℝ)) ≃L[ℝ] FixedModule((b : G)) :=
  let L : (rankOneRootKernel α × (Fin 3 → ℝ)) ≃ₗ[ℝ] FixedModule((b : G)) :=
    (P.rankOneWallCoordinateEquiv hh hα hb (B₀(hc)) (wallForm_lieInvariant hc)
      (wallForm_isSymm hc) (wallForm_nondegenerate hc ha)).trans (e).toLinearEquiv
  L.toContinuousLinearEquiv

/-- The central part of the Harish-Chandra pairing at the wall. -/
def rankOneExponentialSliceCentralForm (a : R.cartanSubgroup h) (hc : HC) :
    LinearMap.BilinForm ℝ (rankOneRootKernel α) :=
  let j := rankOneRootKernelInclusion (α := α) (b := a)
  (wallForm a hc).compl₁₂ j j

/-- The pairing between the two opposite root directions in the fixed tangent algebra. -/
def rankOneExponentialSlicePairing (hc : HC) : ℝ :=
  B₀(hc) (P.rankOneWallPositive hh hα hb) (P.rankOneWallNegative hh hα hb)

local notation "C(" hc "," ha ")" => (P.rankOneExponentialSliceCoordinates hh hα hb hc ha)
local notation "BC(" hc ")" => (rankOneExponentialSliceCentralForm (α := α) b hc)
local notation "c(" hc ")" => (P.rankOneExponentialSlicePairing hh hα hb hc)

theorem rankOneExponentialSliceCoordinates_apply (hc : HC) (ha : IsSplit((b : G)))
    (Z : rankOneRootKernel α) (x : Fin 3 → ℝ) :
    C(hc, ha) (Z, x) = e (rankOneRootKernelInclusion (b := b) Z +
      (x 0 • P.rankOneWallPositive hh hα hb + x 1 • P.rankOneWallNegative hh hα hb +
        x 2 • P.rankOneWallCoroot)) := rfl

theorem rankOneExponentialSlicePairing_ne_zero (hc : HC) (ha : IsSplit((b : G))) : c(hc) ≠ 0 :=
  P.rankOneWallOppositePairing_ne_zero hh hα hb (B₀(hc)) (wallForm_lieInvariant hc)
    (wallForm_isSymm hc) (wallForm_nondegenerate hc ha)

theorem rankOneExponentialSliceCoordinates_pairing (hc : HC) (ha : IsSplit((b : G)))
    (x y : rankOneRootKernel α × (Fin 3 → ℝ)) :
    B(hc) (C(hc, ha) x) (C(hc, ha) y) = BC(hc) x.1 y.1 + rankOneNullBilinForm (c(hc)) x.2 y.2 :=
  P.rankOneWallCoordinateMap_pairing hh hα hb (B₀(hc))
    (wallForm_lieInvariant hc) (wallForm_isSymm hc) x.1 y.1 x.2 y.2

include P hh hα hb in
theorem rankOneExponentialSliceCentralForm_nondegenerate (hc : HC) (ha : IsSplit((b : G))) :
    (BC(hc)).Nondegenerate :=
  nondegenerate_first_of_orthogonalCoordinates (C(hc, ha)).toLinearEquiv (B(hc)) (hB(hc, ha))
    (BC(hc)) (rankOneNullBilinForm (c(hc))) (P.rankOneExponentialSliceCoordinates_pairing hh hα hb hc ha)

set_option maxHeartbeats 1000000 in
/-- In the rank-one exponential slice, the constant quadratic operator is
the central Laplacian plus the scaled null wave operator. -/
theorem bilinFormLaplacian_rankOneExponentialSlice (hc : HC) (ha : IsSplit((b : G)))
    (f : FixedModule((b : G)) → ℂ) (hf : ContDiff ℝ 2 f)
    (Z : rankOneRootKernel α) (u v y : ℝ) :
    bilinFormLaplacian (B(hc)) (hB(hc, ha)) (Module.finBasis ℝ FixedModule((b : G))) f
        (C(hc, ha) (Z, ![u, v, y])) =
      bilinFormLaplacian (BC(hc)) (P.rankOneExponentialSliceCentralForm_nondegenerate hh hα hb hc ha)
          (Module.finBasis ℝ (rankOneRootKernel α)) (fun W => f (C(hc, ha) (W, ![u, v, y]))) Z +
        (2 * c(hc))⁻¹ • rankOneNullWave (fun s t z => f (C(hc, ha) (Z, ![s, t, z]))) u v y := by
  let b₁ := Module.finBasis ℝ (rankOneRootKernel α)
  let b₂ := Pi.basisFun ℝ (Fin 3)
  let hn := P.rankOneExponentialSlicePairing_ne_zero hh hα hb hc ha
  rw [bilinFormLaplacian_basis_independent (B(hc)) (hB(hc, ha)) _
      ((b₁.prod b₂).map (C(hc, ha)).toLinearEquiv),
    bilinFormLaplacian_eq_orthogonalCoordinates (C(hc, ha)) (B(hc)) (hB(hc, ha)) (BC(hc))
      (P.rankOneExponentialSliceCentralForm_nondegenerate hh hα hb hc ha) b₁
      (rankOneNullBilinForm (c(hc))) (rankOneNullBilinForm_nondegenerate hn) b₂
      (P.rankOneExponentialSliceCoordinates_pairing hh hα hb hc ha) hf,
    bilinFormProductLaplacian]
  congr 1
  apply bilinFormLaplacian_rankOneNullBilinForm hn
  exact hf.comp ((C(hc, ha)).contDiff.comp (contDiff_const.prodMk contDiff_id))

end RealCartanRootTriple

end Langlands.RealReductive.RealReductiveGroup
