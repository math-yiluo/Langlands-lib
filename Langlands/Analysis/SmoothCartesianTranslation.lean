import Langlands.Analysis.SymmetricGermDifferential
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # Translation of constant-coefficient operators on smooth germs -/

set_option autoImplicit false

noncomputable section

open Filter
open scoped ContDiff TensorProduct Topology

namespace Langlands.Analysis.SmoothCartesianGerm

variable {E : Type*} [NormedAddCommGroup E]

private theorem tendsto_add_const_base (x : E) :
    Tendsto (fun z => x + z) (𝓝 0) (𝓝 x) := by
  have h : Continuous (fun z : E => x + z) := continuous_const.add continuous_id
  simpa only [add_zero] using h.tendsto (0 : E)

variable [NormedSpace ℝ E]

private theorem contDiffAt_comp_translate {x : E} {f : E → ℂ}
    (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun z => f (x + z)) 0 := by
  have h : ContDiffAt ℝ ∞ f (x + 0) := by simpa only [add_zero] using hf
  exact h.comp 0 (contDiffAt_const.add contDiffAt_id)

/-- Recenter a germ at `x` to the origin by pulling back along `z ↦ x + z`. -/
def recenter (x : E) : SmoothCartesianGerm x →ₐ[ℂ] SmoothCartesianGerm (0 : E) where
  toFun g := ⟨g.val.compTendsto _ (tendsto_add_const_base x), by
    obtain ⟨f, hf, he⟩ := g.property
    exact ⟨_, contDiffAt_comp_translate hf, by rw [← he]; rfl⟩⟩
  map_one' := rfl
  map_zero' := rfl
  map_mul' g h := by
    induction g using SmoothCartesianGerm.inductionOn
    induction h using SmoothCartesianGerm.inductionOn
    rfl
  map_add' g h := by
    induction g using SmoothCartesianGerm.inductionOn
    induction h using SmoothCartesianGerm.inductionOn
    rfl
  commutes' _ := rfl

@[simp]
theorem recenter_ofFunction (x : E) (f : E → ℂ) (hf : ContDiffAt ℝ ∞ f x) :
    recenter x (ofFunction f hf) =
      ofFunction (fun z => f (x + z)) (contDiffAt_comp_translate hf) :=
  rfl

@[simp]
theorem eval_recenter (x : E) (g : SmoothCartesianGerm x) :
    eval 0 (recenter x g) = eval x g := by
  induction g using SmoothCartesianGerm.inductionOn with
  | h f hf => rw [recenter_ofFunction, eval_ofFunction, eval_ofFunction, add_zero]

theorem recenter_directional (x v : E) (g : SmoothCartesianGerm x) :
    recenter x (directional x v g) =
      directional 0 v (recenter x g) := by
  induction g using SmoothCartesianGerm.inductionOn with
  | h f hf =>
    rw [directional_ofFunction, recenter_ofFunction, recenter_ofFunction, directional_ofFunction]
    apply ofFunction_eq_iff.mpr
    exact Eventually.of_forall fun z =>
      congrArg (fun D : E →L[ℝ] ℂ => D v) (fderiv_comp_add_left x).symm

theorem recenter_complexDirectional (x : E) (v : ℂ ⊗[ℝ] E) (g : SmoothCartesianGerm x) :
    recenter x (complexDirectional x v g) =
      complexDirectional 0 v (recenter x g) := by
  induction v using TensorProduct.inductionOn with
  | tmul c v => simp only [complexDirectional_tmul, Derivation.smul_apply, map_smul,
      recenter_directional]
  | add v w hv hw => simp only [map_add, Derivation.add_apply, hv, hw]

/-- Translation intertwines the action of every constant-coefficient symbol. -/
theorem recenter_symmetricDifferential (x : E) (p : SymmetricAlgebra ℂ (ℂ ⊗[ℝ] E))
    (g : SmoothCartesianGerm x) :
    recenter x (symmetricDifferential x p g) =
      symmetricDifferential 0 p (recenter x g) := by
  induction p using SymmetricAlgebra.induction generalizing g with
  | algebraMap c => simp
  | ι v =>
    rw [symmetricDifferential_ι, symmetricDifferential_ι]
    exact recenter_complexDirectional x v g
  | mul p q hp hq => simp only [map_mul, Module.End.mul_apply, hp, hq]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]

end Langlands.Analysis.SmoothCartesianGerm
