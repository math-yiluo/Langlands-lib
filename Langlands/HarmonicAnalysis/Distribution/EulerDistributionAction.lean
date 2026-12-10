import Langlands.HarmonicAnalysis.Distribution.VectorFieldDivergenceTest
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Linear vector fields acting on distributions

The divergence-corrected derivatives of commuting linear fields commute.
In particular the Euler field commutes with every linear field, and all
these operators preserve the support of a distribution.
-/

noncomputable section

open Module TopologicalSpace
open scoped ContDiff Distributions

namespace Langlands.HarmonicAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E}

omit [FiniteDimensional ℝ E] in
theorem vectorFieldDivergence_linear (A : E →L[ℝ] E) (x : E) :
    vectorFieldDivergence A x = LinearMap.trace ℝ E A.toLinearMap := by
  rw [vectorFieldDivergence, A.fderiv]

private theorem fderiv_vectorFieldDivergenceTest_linear
    (A : E →L[ℝ] E) (f : 𝓓(Ω, ℝ)) (x v : E) :
    fderiv ℝ (vectorFieldDivergenceTest A.contDiff.contDiffOn f) x v =
      -(fderiv ℝ (fderiv ℝ f) x v (A x) + fderiv ℝ f x (A v) +
        fderiv ℝ f x v * LinearMap.trace ℝ E A.toLinearMap) := by
  let c := LinearMap.trace ℝ E A.toLinearMap
  have hf := (f.contDiff.differentiable (by simp) x).hasFDerivAt
  have hd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((f.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have he : (vectorFieldDivergenceTest A.contDiff.contDiffOn f : E → ℝ) =
      fun y => -(fderiv ℝ f y (A y) + f y * c) := by
    funext y
    rw [vectorFieldDivergenceTest_apply, vectorFieldDivergence_linear]
  have hg := ((hd.clm_apply A.hasFDerivAt).add (hf.mul_const c)).neg
  change HasFDerivAt (fun y => -(fderiv ℝ f y (A y) + f y * c)) _ x at hg
  rw [he, hg.fderiv]
  change -(fderiv ℝ f x (A v) + fderiv ℝ (fderiv ℝ f) x v (A x) +
    c * fderiv ℝ f x v) = _
  rw [add_comm (fderiv ℝ f x (A v)), mul_comm c]

/-- Commuting linear fields have commuting derivative operators on real
tests, including the divergence terms. -/
theorem commute_vectorFieldDivergenceTest_linear {A B : E →L[ℝ] E}
    (hAB : Commute A B) :
    Commute (vectorFieldDivergenceTest (Ω := Ω) A.contDiff.contDiffOn)
      (vectorFieldDivergenceTest (Ω := Ω) B.contDiff.contDiffOn) := by
  apply ContinuousLinearMap.ext
  intro f
  ext x
  change vectorFieldDivergenceTest A.contDiff.contDiffOn
      (vectorFieldDivergenceTest B.contDiff.contDiffOn f) x =
    vectorFieldDivergenceTest B.contDiff.contDiffOn
      (vectorFieldDivergenceTest A.contDiff.contDiffOn f) x
  simp only [vectorFieldDivergenceTest_apply, fderiv_vectorFieldDivergenceTest_linear,
    vectorFieldDivergence_linear]
  have h := DFunLike.congr_fun hAB.eq x
  change A (B x) = B (A x) at h
  rw [h, f.contDiff.contDiffAt.isSymmSndFDerivAt (by simp) (A x) (B x)]
  ring

/-- The derivative of distributions along a linear vector field relative
to the constant density. -/
def linearFieldDistributionAction (A : E →L[ℝ] E) : End ℂ (𝓓'(Ω, ℂ)) where
  toFun D := D.comp (vectorFieldDivergenceTest A.contDiff.contDiffOn)
  map_add' D T := by apply DFunLike.ext; intro f; rfl
  map_smul' c D := by apply DFunLike.ext; intro f; rfl

@[simp]
theorem linearFieldDistributionAction_apply (A : E →L[ℝ] E) (D : 𝓓'(Ω, ℂ))
    (f : 𝓓(Ω, ℝ)) :
    linearFieldDistributionAction A D f = D (vectorFieldDivergenceTest A.contDiff.contDiffOn f) := rfl

theorem isVanishingOn_linearFieldDistributionAction (A : E →L[ℝ] E) (D : 𝓓'(Ω, ℂ))
    {s : Set E} (hD : Distribution.IsVanishingOn D s) :
    Distribution.IsVanishingOn (linearFieldDistributionAction A D) s := by
  intro f hf
  exact hD _ ((tsupport_vectorFieldDivergenceTest_subset A.contDiff.contDiffOn f).trans hf)

theorem commute_linearFieldDistributionAction {A B : E →L[ℝ] E} (hAB : Commute A B) :
    Commute (linearFieldDistributionAction (Ω := Ω) A) (linearFieldDistributionAction B) := by
  apply LinearMap.ext
  intro D
  apply DFunLike.ext
  intro f
  change D (vectorFieldDivergenceTest B.contDiff.contDiffOn
    (vectorFieldDivergenceTest A.contDiff.contDiffOn f)) =
    D (vectorFieldDivergenceTest A.contDiff.contDiffOn
      (vectorFieldDivergenceTest B.contDiff.contDiffOn f))
  exact congrArg D (DFunLike.congr_fun (commute_vectorFieldDivergenceTest_linear
    (Ω := Ω) hAB).eq f).symm

/-- Distributional Euler differentiation, associated with the identity
linear field. -/
def eulerDistributionAction : End ℂ (𝓓'(Ω, ℂ)) :=
  linearFieldDistributionAction (ContinuousLinearMap.id ℝ E)

end Langlands.HarmonicAnalysis
