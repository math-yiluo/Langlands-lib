import Langlands.Representation.RealReductive.RegularCartanLiftStatement
import Langlands.Representation.RealReductive.InnerTypeRegularCartanProof
import Langlands.Geometry.Manifold.ExponentialConjugationSlice
import Batteries.Tactic.OpenPrivate

/-! # Smooth coordinates near a regular element fixing a Cartan -/

noncomputable section
open Langlands.Archimedean Langlands.Geometry.Manifold
open scoped Manifold ContDiff Topology
set_option autoImplicit false

namespace Langlands.RealReductive

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

open private RealReductiveGroup.splitAbelian_of_innerType from
  Langlands.Representation.RealReductive.InnerTypeRegularCartanProof

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _
local notation "I" => 𝓘(ℝ, R.lieAlgebra)

set_option maxHeartbeats 1000000 in
/-- Use the two projections of the inverse exponential conjugation slice. -/
theorem regularCartanLift : RegularCartanLiftStatement R := by
  have := R.t2Space
  intro hI h hh g hg hfix
  have he : conjugationDifference I g⁻¹ = R.adjointDifference g := by
    apply LinearMap.ext
    intro X
    rw [conjugationDifference, inv_inv]
    exact congrArg (· - X) (R.groupTangentConjugation_eq_adjoint g X)
  have hc : IsCompl (LinearMap.range (conjugationDifference I g))
      (LinearMap.ker (conjugationDifference I g)) := by
    rw [← range_conjugationDifference_inv, ← ker_conjugationDifference_inv, he]
    exact (RealReductiveGroup.splitAbelian_of_innerType R hI hg).1
  have hk : LinearMap.ker (conjugationDifference I g) = h.toSubmodule := by
    rw [← ker_conjugationDifference_inv, he, R.ker_adjointDifference,
      R.fixedSubalgebra_eq_of_isRegular_of_adjoint_fixes hg hh hfix]
  obtain ⟨e, he0, heq⟩ := isLocalDiffeomorphAt_exponentialConjugationSlice I g hc
  have heg : e 0 = g := (heq he0).symm.trans (exponentialConjugationSlice_zero I g)
  have hgt : g ∈ e.target := (congrArg (· ∈ e.target) heg).mp (e.map_source he0)
  have hge : e.symm g = 0 := (congrArg e.symm heg.symm).trans (e.left_inv he0)
  have hs := e.symm.contMDiffOn.contMDiffAt (e.open_target.mem_nhds hgt)
  let P := LinearMap.range (conjugationDifference I g) × LinearMap.ker (conjugationDifference I g)
  let L : P →L[ℝ] R.lieAlgebra :=
    (LinearMap.range (conjugationDifference I g)).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)
  let M : P →L[ℝ] R.lieAlgebra :=
    (LinearMap.ker (conjugationDifference I g)).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)
  have hY (z : G) : M (e.symm z) ∈ h := by
    change M (e.symm z) ∈ h.toSubmodule
    rw [← hk]
    exact (e.symm z).2.property
  refine ⟨L ∘ e.symm, M ∘ e.symm, ?_, ?_, L.contDiff.contMDiff.contMDiffAt.comp g hs,
    M.contDiff.contMDiff.contMDiffAt.comp g hs, hY, ?_, ?_⟩
  · exact (congrArg L hge).trans L.map_zero
  · exact (congrArg M hge).trans M.map_zero
  · intro z Z hZ
    have hz : R.adjoint (R.exp (M (e.symm z))) Z = Z := by
      apply (R.adjoint_eq_self_iff_commute _ _).mpr
      rw [R.coe_toUnits_exp]
      exact (R.commute_of_mem_cartan hh (hY z) hZ).exp_left
    rw [Function.comp_apply, map_mul, LinearEquiv.mul_apply, hz, hfix Z hZ]
  · filter_upwards [e.open_target.mem_nhds hgt] with z hz
    have hz' := (heq (e.map_target hz)).trans (e.right_inv hz)
    simp only [exponentialConjugationSlice, R.boundarylessExponential_eq_exp] at hz'
    exact hz'

end Langlands.RealReductive
