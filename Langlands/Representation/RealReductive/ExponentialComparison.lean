import Langlands.Geometry.Manifold.BoundarylessExponential
import Langlands.Representation.RealReductive.ExponentialChartDifferential
import Langlands.Representation.RealReductive.ExponentialOneParameterLaw

/-! # The intrinsic and ambient exponentials of a real reductive group -/

noncomputable section

set_option autoImplicit false

open Langlands.Geometry.Manifold
open scoped ContDiff Manifold Topology

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)

set_option backward.isDefEq.respectTransparency false in
/-- The intrinsic Lie exponential coincides with the ambient algebra exponential. -/
theorem boundarylessExponential_eq_exp [T2Space G] (X : R.lieAlgebra) :
    boundarylessExponential (G := G) I X = R.exp X := by
  let c (t : ℝ) := R.exp (t • X)
  let V : GroupLieAlgebra I G := X
  have hc0 : c 0 = 1 := by simp [c]
  have hd := R.hasMFDerivAt_of_hasDerivAt_toUnits hc0 (R.hasDerivAt_toUnits_exp_smul X)
  have hc : IsMIntegralCurve c (mulInvariantVectorField V) := by
    intro t
    have ht : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => s - t) t (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id t).sub_const t).hasMFDerivAt
    have hd' := (mdifferentiableAt_mul_left («I» := I) (a := c t) (b := c 0)).hasMFDerivAt.comp 0 hd
    have dh := (show HasMFDerivAt _ _ _ (t - t) _ from (sub_self t).symm ▸ hd').comp
      (f := fun s => s - t) t ht
    have he : (fun x => c t * x) ∘ c ∘ (fun s => s - t) = c := by
      funext s
      simp only [Function.comp_apply, c, ← R.exp_add_smul, add_sub_cancel]
    change HasMFDerivAt _ _ ((fun x => c t * x) ∘ c ∘ (fun s => s - t)) t _ at dh
    rw [he] at dh
    refine dh.congr_mfderiv ?_
    rw [sub_self, hc0]
    apply ContinuousLinearMap.ext
    intro r
    let L : R.lieAlgebra →L[ℝ] R.lieAlgebra := mfderiv I I (fun x => c t * x) 1
    let s : ℝ := r
    change L (s • X) = s • L X
    exact map_smul L s X
  have hv : ContMDiff I (ModelWithCorners.tangent I) 1 (fun z : G =>
      (⟨z, mulInvariantVectorField V z⟩ : TangentBundle I G)) :=
    (contMDiff_mulInvariantVectorField V).of_le (by simp)
  have hzero : boundarylessOneParameterSubgroup V (Multiplicative.ofAdd 0) = 1 :=
    (boundarylessOneParameterSubgroup V).map_one
  have he := congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hv
    (isMIntegralCurve_boundarylessOneParameterSubgroup V) hc (hzero.trans hc0.symm)) 1
  exact he.trans (show c 1 = R.exp X by simp [c])

end Langlands.RealReductive.RealReductiveGroup
