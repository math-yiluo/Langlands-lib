import Langlands.Analysis.MixedParameterDerivatives
import Langlands.HarmonicAnalysis.Distribution.SmoothVectorFieldTest
import Langlands.HarmonicAnalysis.Distribution.VectorFieldLeadingJet

/-! # The shifted normal Euler operator on tests -/

noncomputable section

open Function Set TopologicalSpace
open scoped ContDiff Distributions

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.HarmonicAnalysis

open Langlands.Analysis (fderiv_snd_slice_apply)

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {U : Opens E} {V : Opens W}

local notation "Test" => 𝓓(productTestDomain U V, ℝ)

private def normalLinearField (A : W →L[ℝ] W) : E × W →L[ℝ] E × W :=
  (ContinuousLinearMap.inr ℝ E W).comp (A.comp (ContinuousLinearMap.snd ℝ E W))

/-- The transpose test operator for the linear vector field `(x,y) ↦ (0,A y)`
with a constant correction `b`. -/
def shiftedNormalEulerTest (A : W →L[ℝ] W) (b : ℝ) : Module.End ℝ Test where
  toFun f := -smoothVectorFieldDerivativeTest (normalLinearField A).contDiff.contDiffOn f - b • f
  map_add' f g := by
    apply TestFunction.ext
    intro p
    have hf := f.contDiff.differentiable (by simp) p
    have hg := g.contDiff.differentiable (by simp) p
    change -(fderiv ℝ ((f : E × W → ℝ) + (g : E × W → ℝ)) p (normalLinearField A p)) -
      b * (f p + g p) =
      (-fderiv ℝ f p (normalLinearField A p) - b * f p) +
        (-fderiv ℝ g p (normalLinearField A p) - b * g p)
    rw [fderiv_add hf hg, add_apply]
    ring
  map_smul' c f := by
    apply TestFunction.ext
    intro p
    have hf := f.contDiff.differentiable (by simp) p
    change -(fderiv ℝ (c • (f : E × W → ℝ)) p (normalLinearField A p)) - b * (c * f p) =
      c * (-fderiv ℝ f p (normalLinearField A p) - b * f p)
    rw [fderiv_const_smul hf, smul_apply, smul_eq_mul]
    ring

@[simp]
theorem shiftedNormalEulerTest_apply (A : W →L[ℝ] W) (b : ℝ) (f : Test) (p : E × W) :
    shiftedNormalEulerTest A b f p = -fderiv ℝ f p (0, A p.2) - b * f p := rfl

theorem tsupport_shiftedNormalEulerTest_subset (A : W →L[ℝ] W) (b : ℝ) (f : Test) :
    tsupport (shiftedNormalEulerTest A b f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro p hp
  by_contra h
  apply hp
  rw [shiftedNormalEulerTest_apply, fderiv_of_notMem_tsupport ℝ h, zero_apply,
    image_eq_zero_of_notMem_tsupport h, neg_zero, mul_zero, sub_zero]

private theorem shiftedNormalEulerTest_slice (A : W →L[ℝ] W) (b : ℝ) (f : Test) (x : E) :
    (fun y ↦ shiftedNormalEulerTest A b f (x, y)) =
      -(fun y ↦ fderiv ℝ (fun z ↦ f (x, z)) y (A y)) - b • (fun y ↦ f (x, y)) := by
  funext y
  rw [shiftedNormalEulerTest_apply]
  change -fderiv ℝ f (x, y) (0, A y) - b * f (x, y) =
    -fderiv ℝ (fun z ↦ f (x, z)) y (A y) - b * f (x, y)
  rw [fderiv_snd_slice_apply (f.contDiff.differentiable (by simp) (x, y))]

private theorem contDiff_normalSlice (f : Test) (x : E) :
    ContDiff ℝ ∞ (fun y : W ↦ f (x, y)) :=
  f.contDiff.comp (contDiff_const.prodMk contDiff_id)

private theorem normalSlice_iteratedFDeriv_eq (f : Test) (x : E) (k : ℕ) :
    iteratedFDeriv ℝ k (fun y : W ↦ f (x, y)) 0 = transverseProductJetCLM k f x := by
  let e := ContinuousLinearMap.inr ℝ E W
  let g (p : E × W) := f ((x, 0) + p)
  have hg : ContDiff ℝ ∞ g := f.contDiff.comp (contDiff_const.add contDiff_id)
  have h := e.iteratedFDeriv_comp_right hg (0 : W) (i := k) (by simp)
  have he : (fun y : W ↦ f (x, y)) = g ∘ e := by
    funext y
    simp [g, e]
  rw [he, h]
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    transverseProductJetCLM_apply, g, e, map_zero, ContinuousLinearMap.inr_apply]
  rw [iteratedFDeriv_comp_add_left, add_zero]

variable [FiniteDimensional ℝ W]

/-- At the first possibly nonzero normal jet, the shifted normal Euler
operator acts by the negative sum of the slot actions and the correction. -/
theorem transverseProductJetCLM_shiftedNormalEulerTest (A : W →L[ℝ] W) (b : ℝ)
    (f : Test) (x : E) (k : ℕ)
    (hflat : ∀ j < k, transverseProductJetCLM j f x = 0) :
    transverseProductJetCLM k (shiftedNormalEulerTest A b f) x =
      -jetSlotSum k A (transverseProductJetCLM k f x) - b • transverseProductJetCLM k f x := by
  let g (y : W) := f (x, y)
  have hg : ContDiff ℝ ∞ g := contDiff_normalSlice f x
  have hd : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ g y (A y)) :=
    (hg.fderiv_right (by simp)).clm_apply A.contDiff
  have hflat' (j : ℕ) (hj : j < k) : iteratedFDeriv ℝ j g 0 = 0 :=
    (normalSlice_iteratedFDeriv_eq f x j).trans (hflat j hj)
  have hlead := iteratedFDeriv_vectorField_of_eq_zero isOpen_univ hg A.contDiff.contDiffOn
    (mem_univ (0 : W)) (A.map_zero) k hflat'
  rw [A.fderiv] at hlead
  rw [← normalSlice_iteratedFDeriv_eq, shiftedNormalEulerTest_slice]
  let gA (y : W) := fderiv ℝ g y (A y)
  change iteratedFDeriv ℝ k (-gA - b • g) 0 = _
  have hsub : iteratedFDeriv ℝ k (-gA - b • g) 0 =
      iteratedFDeriv ℝ k (-gA) 0 - iteratedFDeriv ℝ k (b • g) 0 :=
    iteratedFDeriv_sub_apply (f := -gA) (g := b • g)
      (hd.neg.contDiffAt.of_le (by simp)) ((hg.const_smul b).contDiffAt.of_le (by simp))
  rw [hsub, iteratedFDeriv_neg_apply,
    iteratedFDeriv_const_smul_apply (a := b) (hg.contDiffAt.of_le (by simp))]
  change -iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ g y (A y)) 0 - b • iteratedFDeriv ℝ k g 0 = _
  rw [hlead, show iteratedFDeriv ℝ k g 0 = transverseProductJetCLM k f x from
    normalSlice_iteratedFDeriv_eq f x k]

/-- Evaluating the leading normal jet on a tuple of eigenvectors gives a
scalar weight for the shifted Euler action. -/
theorem transverseProductJetCLM_shiftedNormalEulerTest_apply_eigenvectors
    (A : W →L[ℝ] W) (b : ℝ) (f : Test) (x : E) (k : ℕ)
    (hflat : ∀ j < k, transverseProductJetCLM j f x = 0)
    (v : Fin k → W) (a : Fin k → ℝ) (ha : ∀ i, A (v i) = a i • v i) :
    transverseProductJetCLM k (shiftedNormalEulerTest A b f) x v =
      (-b - ∑ i, a i) * transverseProductJetCLM k f x v := by
  rw [transverseProductJetCLM_shiftedNormalEulerTest A b f x k hflat]
  simp only [sub_apply, neg_apply, smul_apply, jetSlotSum_apply, ha,
    ContinuousMultilinearMap.map_update_smul, Function.update_eq_self, smul_eq_mul]
  rw [← Finset.sum_mul]
  ring

end Langlands.HarmonicAnalysis
