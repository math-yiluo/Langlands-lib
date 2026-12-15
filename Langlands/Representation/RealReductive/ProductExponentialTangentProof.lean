import Langlands.Representation.RealReductive.ProductExponentialTangentStatement
import Langlands.Representation.RealReductive.RegularFlagLiftProof

open Langlands.LinearLieGroup Module Langlands.RealReductive.AdjointEnd
open scoped Manifold ContDiff
set_option autoImplicit false
noncomputable section
namespace Langlands.RealReductive

universe u v
attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G)

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞

private theorem smoothProduct {m : ℕ} (a : Fin m → R.lieAlgebra) :
    ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, R.lieAlgebra) ∞ (R.prodExpG a) := by
  induction m with
  | zero =>
    rw [show R.prodExpG a = fun _ => 1 from funext (R.prodExpG_zero_dim a)]
    exact contMDiff_const
  | succ m ih =>
    have he : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.lieAlgebra) ∞ R.exp := by
      let := R.rangeChartedSpace
      exact (R.contMDiff_rangeEquiv_and_symm ∞).2.comp R.isExpLieAlgebra.contMDiff_expG
    rw [show R.prodExpG a = fun t => R.exp (t 0 • a 0) *
      R.prodExpG (fun i => a i.succ) (fun i => t i.succ) from funext (R.prodExpG_succ a)]
    have hs : ContDiff ℝ ∞ (fun t : Fin (m+1) → ℝ => t 0 • a 0) :=
      ((ContinuousLinearMap.proj 0 : (Fin (m+1) → ℝ) →L[ℝ] ℝ).smulRight (a 0)).contDiff
    have ht : ContDiff ℝ ∞ (fun t : Fin (m+1) → ℝ => fun i : Fin m => t i.succ) :=
      contDiff_pi.2 fun i => contDiff_apply ℝ (fun _ => ℝ) i.succ
    exact (he.comp hs.contMDiff).mul ((ih (fun i => a i.succ)).comp ht.contMDiff)

open private smoothAdjointExp from Langlands.Representation.RealReductive.RegularFlagLiftProof

set_option maxHeartbeats 700000 in
theorem productExponentialTangent : ProductExponentialTangentStatement R := by
  intro m a g γ x y
  let E := Module.End ℂ R.complexLieAlgebra
  have hg : ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, R.lieAlgebra) 1 γ :=
    (contMDiff_const.mul (smoothProduct R a)).of_le (by simp)
  have hy : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, E) 1 (fun z => (R.complexAdjointUnits z).val) :=
    fun z => R.contMDiffAt_iff_contDiffAt_mul_exp.mpr (smoothAdjointExp R z).contDiffAt
  let X := fun i => (a i : A)
  have hx : x = fun t => (R.toUnits g).val * prodExpVal X t := by
    funext t
    simp only [x, γ, map_mul, Units.val_mul]
    change _ * ((R.rangeEquiv (R.prodExpG a t)).val).val = _
    rw [R.rangeEquiv_prodExpG, R.isExpLieAlgebra.val_prodExp]
  refine ⟨hg, ?_, contMDiff_iff_contDiff.mp (hy.comp hg), ?_⟩
  · rw [hx]
    exact contDiff_const.mul ((contDiff_prodExpVal X).of_le (by simp))
  · intro v
    rw [hx, ((hasFDerivAt_prodExpVal_zero X).const_mul (R.toUnits g).val).fderiv,
      a.equivFun_symm_apply]
    simp [X]

end Langlands.RealReductive
