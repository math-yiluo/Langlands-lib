import Langlands.Analysis.SmoothCartesianGerm
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Germ

/-! # Constant directional equations restricted to real affine lines -/

noncomputable section

open Filter Function
open scoped BigOperators ContDiff Topology

set_option autoImplicit false

namespace Langlands.Analysis.SmoothCartesianGerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiff_affineLine (y w : E) :
    ContDiff ℝ ∞ (fun t : ℝ => y + t • w) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

/-- Pull back a smooth germ through the real parametrization `s ↦ y + s • w`. -/
def affineLinePullback (y w : E) (t : ℝ) :
    SmoothCartesianGerm (y + t • w) →ₗ[ℂ] SmoothCartesianGerm t where
  toFun g :=
    ⟨g.val.compTendsto (fun s : ℝ => y + s • w)
      ((contDiff_affineLine y w).continuous.continuousAt (x := t)), by
      induction g using SmoothCartesianGerm.inductionOn with
      | h f hf =>
        exact ⟨fun s => f (y + s • w), hf.comp t (contDiff_affineLine y w).contDiffAt, rfl⟩⟩
  map_add' f g := by
    induction f using SmoothCartesianGerm.inductionOn with
    | h f hf =>
      induction g using SmoothCartesianGerm.inductionOn with
      | h g hg => rfl
  map_smul' c f := by
    induction f using SmoothCartesianGerm.inductionOn with
    | h f hf => rfl

theorem affineLinePullback_ofFunction (y w : E) (t : ℝ)
    {f : E → ℂ} (hf : ContDiffAt ℝ ∞ f (y + t • w)) :
    affineLinePullback y w t (ofFunction f hf) =
      ofFunction (fun s => f (y + s • w)) (hf.comp t (contDiff_affineLine y w).contDiffAt) :=
  rfl

/-- The pullback carries differentiation in direction `w` to differentiation in
direction `1` on the real parameter line. -/
theorem affineLinePullback_directional (y w : E) (t : ℝ) (g : SmoothCartesianGerm (y + t • w)) :
    affineLinePullback y w t (directional (y + t • w) w g) =
      directional t 1 (affineLinePullback y w t g) := by
  induction g using SmoothCartesianGerm.inductionOn with
  | h f hf =>
    rw [directional_ofFunction, affineLinePullback_ofFunction, affineLinePullback_ofFunction,
      directional_ofFunction]
    apply ofFunction_eq_iff.mpr
    have hdiff : ∀ᶠ u in 𝓝 (y + t • w), DifferentiableAt ℝ f u :=
      ((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ hu =>
        hu.differentiableAt one_ne_zero
    filter_upwards [((contDiff_affineLine y w).continuous.continuousAt (x := t)).eventually hdiff]
      with s hs
    change fderiv ℝ f (y + s • w) w = fderiv ℝ (fun r => f (y + r • w)) s 1
    rw [fderiv_apply_one_eq_deriv]
    have hline : HasDerivAt (fun r : ℝ => y + r • w) w s := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id s).smul_const w).const_add y
    exact (hs.hasFDerivAt.comp_hasDerivAt s hline).deriv.symm

private theorem affineLinePullback_directional_pow (y w : E) (t : ℝ) (j : ℕ)
    (g : SmoothCartesianGerm (y + t • w)) :
    affineLinePullback y w t (((directional (y + t • w) w).toLinearMap ^ j) g) =
      ((directional t (1 : ℝ)).toLinearMap ^ j) (affineLinePullback y w t g) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    change affineLinePullback y w t (directional (y + t • w) w _) = directional t 1 _
    rw [affineLinePullback_directional, ih]

private theorem contDiffAt_iteratedDeriv_infty (t : ℝ) {f : ℝ → ℂ}
    (hf : ContDiffAt ℝ ∞ f t) (j : ℕ) :
    ContDiffAt ℝ ∞ (iteratedDeriv j f) t := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ih.derivWithin (by simp)

private theorem directional_one_pow (t : ℝ) {f : ℝ → ℂ} (hf : ContDiffAt ℝ ∞ f t) (j : ℕ) :
    ((directional t (1 : ℝ)).toLinearMap ^ j) (ofFunction f hf) =
      ofFunction (iteratedDeriv j f) (contDiffAt_iteratedDeriv_infty t hf j) := by
  induction j with
  | zero => simp only [pow_zero, Module.End.one_apply, iteratedDeriv_zero]
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    change directional t 1 (ofFunction _ _) = _
    rw [directional_ofFunction]
    apply ofFunction_eq_iff.mpr
    exact Eventually.of_forall fun s => by
      change fderiv ℝ (iteratedDeriv j f) s 1 = iteratedDeriv (j + 1) f s
      rw [iteratedDeriv_succ, fderiv_apply_one_eq_deriv]

private def germValue (t : ℝ) : SmoothCartesianGerm t →ₗ[ℂ] ℂ where
  toFun g := g.val.value
  map_add' f g := by
    induction f using SmoothCartesianGerm.inductionOn with
    | h f hf =>
      induction g using SmoothCartesianGerm.inductionOn with
      | h g hg => rfl
  map_smul' c g := by
    induction g using SmoothCartesianGerm.inductionOn with
    | h g hg => rfl

private theorem germValue_ofFunction (t : ℝ) {f : ℝ → ℂ} (hf : ContDiffAt ℝ ∞ f t) :
    germValue t (ofFunction f hf) = f t :=
  rfl

/-- A polynomial differential equation for a smooth germ gives the corresponding
ordinary differential equation at a parameter on the affine line. -/
def SmoothCartesianGermAffineLineStatement : Prop :=
  ∀ (y w : E) (t : ℝ) (f : E → ℂ) (hf : ContDiffAt ℝ ∞ f (y + t • w)) (p : Polynomial ℂ),
    Polynomial.aeval (directional (y + t • w) w).toLinearMap p (ofFunction f hf) = 0 →
    ∑ j ∈ Finset.range (p.natDegree + 1),
      p.coeff j * iteratedDeriv j (fun s => f (y + s • w)) t = 0

theorem smoothCartesianGermAffineLine : SmoothCartesianGermAffineLineStatement (E := E) := by
  intro y w t f hf p hp
  have h := congrArg (germValue t ∘ affineLinePullback y w t) hp
  simpa only [Function.comp_apply, Polynomial.aeval_eq_sum_range, LinearMap.sum_apply,
    LinearMap.smul_apply, map_sum, map_smul, map_zero, affineLinePullback_directional_pow,
    affineLinePullback_ofFunction, directional_one_pow, germValue_ofFunction, smul_eq_mul] using h

end Langlands.Analysis.SmoothCartesianGerm
