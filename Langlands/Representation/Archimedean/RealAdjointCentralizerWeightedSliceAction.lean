import Langlands.HarmonicAnalysis.Distribution.BilinFormLaplacianWeightedTest
import Langlands.Representation.Archimedean.RealAdjointCentralizerQuadraticWeight
import Langlands.Representation.Archimedean.RealAdjointCentralizerSliceQuadraticAction

/-! # The square-root weighted quadratic action on a real adjoint slice -/

noncomputable section

open Filter Module Set TopologicalSpace
open scoped ContDiff Distributions Topology
open Langlands.Algebra Langlands.Analysis Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] {s : L}

local notation "P" => LinearMap.range (LieAlgebra.ad ℝ L s)
local notation "Z" => adjointCentralizer (K := ℝ) s

private local instance (priority := 1100) : NormedAddCommGroup Z := realLieAlgebraNorm Z
private local instance (priority := 1100) : NormedSpace ℝ Z := realLieAlgebraNormedSpace Z
private local instance : MetricSpace Z := (realLieAlgebraNorm Z).toMetricSpace
private local instance : UniformSpace Z := (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace
private local instance : TopologicalSpace Z :=
  (realLieAlgebraNorm Z).toMetricSpace.toUniformSpace.toTopologicalSpace

variable (s) in
/-- The square-root transverse weight in translated affine slice coordinates. -/
def realAdjointCentralizerSliceWeight (z : Z) : ℝ :=
  adjointTransverseWeight s (⟨s, lie_self s⟩ + z)

omit [FiniteDimensional ℝ L] in
theorem adjointTransverseDeterminant_ne_zero_of_isUnit {x : Z}
    (hx : IsUnit (adjointCentralizerTransverseAction s x)) :
    adjointTransverseDeterminant s x ≠ 0 := by
  let a := LinearMap.GeneralLinearGroup.toLinearEquiv hx.unit
  have ha : (a : P →ₗ[ℝ] P) = adjointCentralizerTransverseAction s x := hx.unit_spec
  rw [adjointTransverseDeterminant, ← ha]
  exact a.isUnit_det'.ne_zero

omit [FiniteDimensional ℝ L] in
theorem realAdjointCentralizerSliceWeight_pos {z : Z}
    (hz : IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + z))) :
    0 < realAdjointCentralizerSliceWeight s z :=
  Real.sqrt_pos.mpr (abs_pos.mpr (adjointTransverseDeterminant_ne_zero_of_isUnit hz))

theorem contDiffOn_realAdjointCentralizerSliceWeight {V : Opens Z}
    (hx : ∀ z ∈ V, IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + z))) :
    ContDiffOn ℝ ∞ (realAdjointCentralizerSliceWeight s) V := by
  intro z hz
  have h := contDiffAt_adjointTransverseWeight (adjointTransverseDeterminant_ne_zero_of_isUnit (hx z hz))
  exact (h.comp z (contDiff_const.add contDiff_id).contDiffAt).contDiffWithinAt

section WeightedAction

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- In affine slice coordinates the drift is twice the logarithmic gradient
of the square-root transverse weight. -/
theorem fderiv_realAdjointCentralizerSliceWeight_pairing
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L)
    (hnd : B.Nondegenerate) (hSymm : B.IsSymm) (hs : (LieAlgebra.ad ℝ L s).IsSemisimple)
    (bP : Basis κ ℝ P) {z : Z}
    (hx : IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + z))) (y : Z) :
    let cP := (B.restrict P).dualBasis (nondegenerate_restrict_adjointRange B hB hnd hSymm hs) bP
    fderiv ℝ (realAdjointCentralizerSliceWeight s) z y =
      (realAdjointCentralizerSliceWeight s z / 2) *
        B (realAdjointCentralizerRadialDrift hs cP bP (⟨s, lie_self s⟩ + z) : L) (y : L) := by
  intro cP
  let BP := B.restrict P
  let hP := nondegenerate_restrict_adjointRange B hB hnd hSymm hs
  have hSymmP : BP.IsSymm := ⟨fun u v ↦ hSymm.eq (u : L) (v : L)⟩
  have hb : BP.dualBasis hP cP = bP := BP.dualBasis_dualBasis hP hSymmP bP
  have hdual (i : κ) (w : P) : B (w : L) (bP i : L) = cP.repr w i := by
    change BP w (bP i) = _
    rw [hSymmP.eq, ← hb]
    exact bilinForm_dualBasis_apply_eq_repr BP hP cP i w
  let x : Z := ⟨s, lie_self s⟩ + z
  have hdet := adjointTransverseDeterminant_ne_zero_of_isUnit hx
  have hδ := ((contDiffAt_adjointTransverseWeight hdet).differentiableAt (by simp)).hasFDerivAt
  have ht := (hasFDerivAt_id (𝕜 := ℝ) z).const_add (⟨s, lie_self s⟩ : Z)
  have h := DFunLike.congr_fun (hδ.comp z ht).fderiv y
  change fderiv ℝ (realAdjointCentralizerSliceWeight s) z y =
    fderiv ℝ (adjointTransverseWeight s) x y at h
  rw [h, fderiv_adjointTransverseWeight_apply hdet,
    ← bilinForm_realAdjointCentralizerRadialDrift_eq_deriv_log B hB hnd hSymm hs cP bP hdual hx y]
  rfl

/-- Multiplication by the affine square-root weight intertwines the radial
test operator with the centralizer quadratic operator minus its weight potential. -/
theorem realAdjointCentralizerRadialTestCLM_comp_sliceWeight {V : Opens Z}
    (hs : (LieAlgebra.ad ℝ L s).IsSemisimple)
    (hx : ∀ z ∈ V, IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + z)))
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L) (hnd : B.Nondegenerate)
    (hSymm : B.IsSymm) (bP : Basis κ ℝ P) :
    let BZ := B.restrict (Z).toSubmodule
    let hZ := nondegenerate_restrict_adjointCentralizer B hB hnd hSymm hs
    let bZ := Module.finBasis ℝ Z
    let hδ := contDiffOn_realAdjointCentralizerSliceWeight hx
    let hQ := contDiffOn_bilinFormLaplacianWeightPotential (E := Z) BZ hZ hδ
      (fun z hz ↦ (realAdjointCentralizerSliceWeight_pos (hx z hz)).ne')
    (localScalarMultiplierCLM hδ).comp
        (bilinFormLaplacianTestCLM (E := Z) BZ hZ bZ - localScalarMultiplierCLM hQ) =
      (realAdjointCentralizerRadialTestCLM hs hx B hB hnd hSymm bZ bP).comp
        (localScalarMultiplierCLM hδ) := by
  intro BZ hZ bZ hδ hQ
  let cP := (B.restrict P).dualBasis (nondegenerate_restrict_adjointRange B hB hnd hSymm hs) bP
  have hSymmZ : BZ.IsSymm := ⟨fun u v ↦ hSymm.eq (u : L) (v : L)⟩
  have hW : ContDiffOn ℝ ∞ (fun z : Z ↦
      realAdjointCentralizerRadialDrift hs cP bP (⟨s, lie_self s⟩ + z)) V :=
    (contDiffOn_realAdjointCentralizerRadialDrift hs cP bP).comp
      (contDiff_const.add contDiff_id).contDiffOn hx
  exact bilinFormLaplacianTestCLM_comp_weightPotential (E := Z) BZ hZ hSymmZ hδ
    (fun z hz ↦ (realAdjointCentralizerSliceWeight_pos (hx z hz)).ne') hW
    (fun z hz y ↦ fderiv_realAdjointCentralizerSliceWeight_pairing B hB hnd hSymm hs bP (hx z hz) y)

/-- A radial eigendistribution multiplied by the affine square-root weight is
an eigendistribution for the quadratic action with the weight potential subtracted. -/
theorem realAdjointCentralizerWeightedSliceFactor_eigen {V : Opens Z}
    (hs : (LieAlgebra.ad ℝ L s).IsSemisimple)
    (hx : ∀ z ∈ V, IsUnit (adjointCentralizerTransverseAction s (⟨s, lie_self s⟩ + z)))
    (B : LinearMap.BilinForm ℝ L) (hB : B.lieInvariant L) (hnd : B.Nondegenerate)
    (hSymm : B.IsSymm) (bP : Basis κ ℝ P) (S : 𝓓'(V, ℂ)) (eigenvalue : ℂ)
    (hS : S.comp (realAdjointCentralizerRadialTestCLM hs hx B hB hnd hSymm
      (Module.finBasis ℝ Z) bP) = eigenvalue • S) :
    let BZ := B.restrict (Z).toSubmodule
    let hZ := nondegenerate_restrict_adjointCentralizer B hB hnd hSymm hs
    let hδ := contDiffOn_realAdjointCentralizerSliceWeight hx
    let hQ := contDiffOn_bilinFormLaplacianWeightPotential (E := Z) BZ hZ hδ
      (fun z hz ↦ (realAdjointCentralizerSliceWeight_pos (hx z hz)).ne')
    (S.comp (localScalarMultiplierCLM hδ)).comp
        (bilinFormLaplacianTestCLM (E := Z) BZ hZ (Module.finBasis ℝ Z) -
          localScalarMultiplierCLM hQ) =
      eigenvalue • (S.comp (localScalarMultiplierCLM hδ)) := by
  intro BZ hZ hδ hQ
  apply DFunLike.ext
  intro f
  have h := DFunLike.congr_fun
    (realAdjointCentralizerRadialTestCLM_comp_sliceWeight hs hx B hB hnd hSymm bP) f
  exact (congrArg S h).trans (DFunLike.congr_fun hS (localScalarMultiplierCLM hδ f))

end WeightedAction

end Langlands.Archimedean
