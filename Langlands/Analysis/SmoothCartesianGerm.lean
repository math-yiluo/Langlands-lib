import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Smooth complex-valued germs and constant directional derivations -/

noncomputable section

open Filter
open scoped ContDiff TensorProduct Topology

namespace Langlands.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private local instance (x : E) : Algebra ℂ (Germ (𝓝 x) ℂ) :=
  ((Germ.coeRingHom (𝓝 x)).comp
    { toFun := fun c _ => c
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }).toAlgebra

/-- Germs at `x` represented by complex-valued functions smooth at `x`. -/
def smoothCartesianGermAlgebra (x : E) : Subalgebra ℂ (Germ (𝓝 x) ℂ) where
  carrier := {g | ∃ f : E → ℂ, ContDiffAt ℝ ∞ f x ∧ Germ.ofFun f = g}
  algebraMap_mem' c := ⟨fun _ => c, contDiffAt_const, rfl⟩
  zero_mem' := ⟨0, contDiffAt_const, rfl⟩
  one_mem' := ⟨1, contDiffAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, rfl⟩

/-- The commutative complex algebra of smooth germs at `x`. -/
abbrev SmoothCartesianGerm (x : E) := ↥(smoothCartesianGermAlgebra x)

namespace SmoothCartesianGerm

variable {x : E}

/-- The germ of a function smooth at the base point. -/
def ofFunction (f : E → ℂ) (hf : ContDiffAt ℝ ∞ f x) : SmoothCartesianGerm x :=
  ⟨Germ.ofFun f, f, hf, rfl⟩

theorem ofFunction_eq_iff {f g : E → ℂ} {hf : ContDiffAt ℝ ∞ f x}
    {hg : ContDiffAt ℝ ∞ g x} :
    ofFunction f hf = ofFunction g hg ↔ f =ᶠ[𝓝 x] g :=
  Subtype.ext_iff.trans Germ.coe_eq

@[elab_as_elim]
theorem inductionOn (g : SmoothCartesianGerm x) {P : SmoothCartesianGerm x → Prop}
    (h : ∀ (f : E → ℂ) (hf : ContDiffAt ℝ ∞ f x), P (ofFunction f hf)) : P g := by
  obtain ⟨u, f, hf, rfl⟩ := g
  exact h f hf

/-- A smooth germ with nonzero value at the base point has a reciprocal germ. -/
theorem isUnit_ofFunction {f : E → ℂ} (hf : ContDiffAt ℝ ∞ f x) (h : f x ≠ 0) :
    IsUnit (ofFunction f hf) := by
  let g := ofFunction (fun y => (f y)⁻¹) (hf.inv h)
  have hg : ofFunction f hf * g = 1 := by
    apply (ofFunction_eq_iff (hf := hf.mul (hf.inv h)) (hg := contDiffAt_const)).2
    filter_upwards [hf.continuousAt.eventually (eventually_ne_nhds h)] with y hy
    exact mul_inv_cancel₀ hy
  exact ⟨⟨ofFunction f hf, g, hg,
    show g * ofFunction f hf = 1 from (mul_comm _ _).trans hg⟩, rfl⟩

private theorem eventually_differentiableAt {f : E → ℂ} (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ hy =>
    hy.differentiableAt one_ne_zero

private def germDerivative (v : E) : Germ (𝓝 x) ℂ → Germ (𝓝 x) ℂ :=
  Germ.map' (fun f y => fderiv ℝ f y v) fun _ _ h =>
    h.fderiv.mono fun _ hy => congrArg (fun L : E →L[ℝ] ℂ => L v) hy

private theorem contDiffAt_directional {f : E → ℂ} (hf : ContDiffAt ℝ ∞ f x) (v : E) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y v) x :=
  (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

private def directionalMap (x : E) (v : E) : SmoothCartesianGerm x →ₗ[ℂ] SmoothCartesianGerm x where
  toFun g := ⟨germDerivative v g.val, by
    obtain ⟨f, hf, he⟩ := g.property
    refine ⟨_, contDiffAt_directional hf v, ?_⟩
    rw [← he]
    rfl⟩
  map_add' f g := by
    induction f using SmoothCartesianGerm.inductionOn with
    | h f hf =>
      induction g using SmoothCartesianGerm.inductionOn with
      | h g hg =>
        apply (ofFunction_eq_iff (hf := contDiffAt_directional (hf.add hg) v)
          (hg := (contDiffAt_directional hf v).add (contDiffAt_directional hg v))).2
        filter_upwards [eventually_differentiableAt hf, eventually_differentiableAt hg] with y hy hz
        change fderiv ℝ (f + g) y v = fderiv ℝ f y v + fderiv ℝ g y v
        rw [fderiv_add hy hz, add_apply]
  map_smul' c f := by
    induction f using SmoothCartesianGerm.inductionOn with
    | h f hf =>
      apply (ofFunction_eq_iff (hf := contDiffAt_directional (hf.const_smul c) v)
        (hg := (contDiffAt_directional hf v).const_smul c)).2
      filter_upwards [eventually_differentiableAt hf] with y hy
      change fderiv ℝ (c • f) y v = c • fderiv ℝ f y v
      rw [fderiv_const_smul hy, smul_apply]

/-- Differentiation of a smooth germ in the constant real direction `v`. -/
def directional (x v : E) : Derivation ℂ (SmoothCartesianGerm x) (SmoothCartesianGerm x) :=
  Derivation.mk' (directionalMap x v) fun f g => by
    induction f using SmoothCartesianGerm.inductionOn with
    | h f hf =>
      induction g using SmoothCartesianGerm.inductionOn with
      | h g hg =>
        apply (ofFunction_eq_iff (hf := contDiffAt_directional (hf.mul hg) v)
          (hg := (hf.mul (contDiffAt_directional hg v)).add
            (hg.mul (contDiffAt_directional hf v)))).2
        filter_upwards [eventually_differentiableAt hf, eventually_differentiableAt hg] with y hy hz
        change fderiv ℝ (f * g) y v = f y * fderiv ℝ g y v + g y * fderiv ℝ f y v
        rw [fderiv_mul hy hz]
        simp only [add_apply, smul_apply, smul_eq_mul]

theorem directional_ofFunction (v : E) {f : E → ℂ} (hf : ContDiffAt ℝ ∞ f x) :
    directional x v (ofFunction f hf) =
      ofFunction (fun y => fderiv ℝ f y v) (contDiffAt_directional hf v) := rfl

private theorem fderiv_directional_comm {f : E → ℂ} {y : E} (hf : ContDiffAt ℝ 2 f y)
    (v w : E) :
    fderiv ℝ (fun z => fderiv ℝ f z v) y w = fderiv ℝ (fun z => fderiv ℝ f z w) y v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h (u : E) :
      fderiv ℝ (fun z => fderiv ℝ f z u) y = (fderiv ℝ (fderiv ℝ f) y).flip u := by
    rw [fderiv_clm_apply hd (differentiableAt_const u), fderiv_const_apply,
      ContinuousLinearMap.comp_zero, zero_add]
  rw [h v, h w]
  exact (hf.isSymmSndFDerivAt (by simp)) w v

theorem directional_commute (x v w : E) :
    Commute (directional x v).toLinearMap (directional x w).toLinearMap := by
  apply LinearMap.ext
  intro g
  induction g using SmoothCartesianGerm.inductionOn with
  | h f hf =>
    change directional x v (directional x w (ofFunction f hf)) =
      directional x w (directional x v (ofFunction f hf))
    rw [directional_ofFunction, directional_ofFunction, directional_ofFunction, directional_ofFunction]
    apply ofFunction_eq_iff.mpr
    filter_upwards [(hf.of_le (m := 2) (by simp)).eventually (by simp)] with y hy
    exact fderiv_directional_comm hy w v

private def directionalLinear (x : E) :
    E →ₗ[ℝ] Derivation ℂ (SmoothCartesianGerm x) (SmoothCartesianGerm x) where
  toFun := directional x
  map_add' v w := by
    apply Derivation.ext
    intro g
    induction g using SmoothCartesianGerm.inductionOn with
    | h f hf =>
      rw [Derivation.add_apply, directional_ofFunction, directional_ofFunction,
        directional_ofFunction]
      apply (ofFunction_eq_iff
        (hg := (contDiffAt_directional hf v).add (contDiffAt_directional hf w))).mpr
      exact Eventually.of_forall fun y => map_add (fderiv ℝ f y) v w
  map_smul' c v := by
    apply Derivation.ext
    intro g
    induction g using SmoothCartesianGerm.inductionOn with
    | h f hf =>
      rw [Derivation.smul_apply, directional_ofFunction, directional_ofFunction]
      apply ofFunction_eq_iff.mpr
      · exact Eventually.of_forall fun y => map_smul (fderiv ℝ f y) c v
      · change ContDiffAt ℝ ∞ (fun y => (c : ℂ) * fderiv ℝ f y v) x
        exact contDiffAt_const.mul (contDiffAt_directional hf v)

/-- Constant directional derivatives extended complex-linearly in the direction. -/
def complexDirectional (x : E) :
    ℂ ⊗[ℝ] E →ₗ[ℂ] Derivation ℂ (SmoothCartesianGerm x) (SmoothCartesianGerm x) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun c => c • directionalLinear x
      map_add' := fun c d => add_smul c d (directionalLinear x)
      map_smul' := fun c d => smul_assoc c d (directionalLinear x) }

@[simp]
theorem complexDirectional_tmul (x : E) (c : ℂ) (v : E) :
    complexDirectional x (c ⊗ₜ[ℝ] v) = c • directional x v :=
  rfl

theorem complexDirectional_commute (x : E) (v w : ℂ ⊗[ℝ] E) :
    Commute (complexDirectional x v).toLinearMap (complexDirectional x w).toLinearMap := by
  induction v using TensorProduct.inductionOn with
  | add v₁ v₂ h₁ h₂ =>
    rw [map_add, Derivation.coe_add_linearMap]
    exact h₁.add_left h₂
  | tmul c v =>
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ h₁ h₂ =>
      rw [map_add, Derivation.coe_add_linearMap]
      exact h₁.add_right h₂
    | tmul d w =>
      have h := DFunLike.congr_fun (directional_commute x v w).eq
      apply LinearMap.ext
      intro g
      simp only [complexDirectional_tmul, Derivation.coe_smul_linearMap, Module.End.mul_apply,
        LinearMap.smul_apply, map_smul, smul_smul]
      rw [mul_comm c d]
      exact congrArg ((d * c) • ·) (h g)

end SmoothCartesianGerm
end Langlands.Analysis
