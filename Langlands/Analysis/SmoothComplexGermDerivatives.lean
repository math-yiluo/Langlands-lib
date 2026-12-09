import Langlands.Analysis.SmoothIteratedFDerivSymm
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.Derivation.Basic

/-!
# Directional derivations on smooth complex-valued germs

A directional derivative depends only on the germ at the point. Smooth
germs form an algebra over `ℂ`, and fixed-direction derivatives are
commuting derivations of this algebra over `ℂ`.
-/

open Filter Function Topology
open scoped ContDiff

namespace Langlands.Analysis

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Germs at `x` represented by complex-valued functions smooth at `x`. -/
def smoothComplexGermRing (x : E) : Subring (Germ (𝓝 x) ℂ) where
  carrier := {g | ∃ f : E → ℂ, ContDiffAt ℝ ∞ f x ∧ (f : Germ (𝓝 x) ℂ) = g}
  zero_mem' := ⟨0, contDiffAt_const, rfl⟩
  one_mem' := ⟨1, contDiffAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, Germ.coe_add f g⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, Germ.coe_neg f⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, Germ.coe_mul f g⟩

/-- The ring of smooth complex-valued germs at a real normed-space point. -/
abbrev SmoothComplexGerm (x : E) := ↥(smoothComplexGermRing x)

namespace SmoothComplexGerm

variable {x : E}

/-- Form the smooth germ of a function smooth at the specified point. -/
def ofFun {f : E → ℂ} (hf : ContDiffAt ℝ ∞ f x) : SmoothComplexGerm x :=
  ⟨f, f, hf, rfl⟩

theorem ofFun_eq_iff {f g : E → ℂ} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ofFun hf = ofFun hg ↔ f =ᶠ[𝓝 x] g := by
  rw [Subtype.ext_iff]
  exact Germ.coe_eq

@[elab_as_elim]
theorem inductionOn (a : SmoothComplexGerm x) {P : SmoothComplexGerm x → Prop}
    (h : ∀ (f : E → ℂ) (hf : ContDiffAt ℝ ∞ f x), P (ofFun hf)) : P a := by
  rcases a with ⟨g, f, hf, rfl⟩
  exact h f hf

private def const (x : E) : ℂ →+* SmoothComplexGerm x :=
  { toFun := fun c => ofFun (contDiffAt_const (c := c))
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl }

instance : Algebra ℂ (SmoothComplexGerm x) := (const x).toAlgebra

theorem ofFun_const (c : ℂ) :
    ofFun (x := x) (contDiffAt_const (c := c)) = algebraMap ℂ (SmoothComplexGerm x) c := rfl

theorem ofFun_add {f g : E → ℂ} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ofFun (hf.add hg) = ofFun hf + ofFun hg := rfl

theorem ofFun_sub {f g : E → ℂ} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ofFun (hf.sub hg) = ofFun hf - ofFun hg := rfl

theorem ofFun_mul {f g : E → ℂ} (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ofFun (hf.mul hg) = ofFun hf * ofFun hg := rfl

/-- Evaluation at the base point of the germ. -/
def eval (x : E) : SmoothComplexGerm x →+* ℂ :=
  { toFun := fun a => a.val.liftOn (fun f => f x) fun _ _ h => h.eq_of_nhds
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun a b => inductionOn a fun _ _ => inductionOn b fun _ _ => rfl
    map_mul' := fun a b => inductionOn a fun _ _ => inductionOn b fun _ _ => rfl }

@[simp]
theorem eval_ofFun {f : E → ℂ} (hf : ContDiffAt ℝ ∞ f x) :
    eval x (ofFun hf) = f x := rfl

theorem contDiffAt_directionalDerivative {f : E → ℂ}
    (hf : ContDiffAt ℝ ∞ f x) (v : E) :
    ContDiffAt ℝ ∞ (fun y => fderiv ℝ f y v) x :=
  (hf.fderiv_right (by simp)).clm_apply contDiffAt_const

private theorem eventually_contDiffAt_one {f : E → ℂ} (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 f y :=
  (hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)

private def derivativeLinear (x v : E) : Module.End ℂ (SmoothComplexGerm x) where
  toFun := fun a =>
    ⟨Germ.map' (fun f y => fderiv ℝ f y v)
      (fun _ _ h => (h.fderiv (𝕜 := ℝ)).mono fun _ hy =>
        congrArg (fun L : E →L[ℝ] ℂ => L v) hy) a.val,
    inductionOn a fun f hf => ⟨fun y => fderiv ℝ f y v, contDiffAt_directionalDerivative hf v, rfl⟩⟩
  map_add' := fun a b => inductionOn a fun f hf => inductionOn b fun g hg => by
    change ofFun (contDiffAt_directionalDerivative (hf.add hg) v) =
      ofFun ((contDiffAt_directionalDerivative hf v).add (contDiffAt_directionalDerivative hg v))
    apply (ofFun_eq_iff _ _).mpr
    filter_upwards [eventually_contDiffAt_one hf, eventually_contDiffAt_one hg] with y hfy hgy
    exact congrArg (fun L : E →L[ℝ] ℂ => L v)
      (fderiv_add (hfy.differentiableAt_one) (hgy.differentiableAt_one))
  map_smul' := fun c a => inductionOn a fun f hf => by
    have hc : ContDiffAt ℝ ∞ (fun _ : E => c) x := contDiffAt_const
    have hsf : ContDiffAt ℝ ∞ (c • f) x := hc.smul hf
    change ofFun (contDiffAt_directionalDerivative hsf v) =
      ofFun (hc.smul (contDiffAt_directionalDerivative hf v))
    apply (ofFun_eq_iff _ _).mpr
    filter_upwards [eventually_contDiffAt_one hf] with y hfy
    exact congrArg (fun L : E →L[ℝ] ℂ => L v)
      (fderiv_const_smul hfy.differentiableAt_one c)

/-- Derivation of a smooth germ in the constant direction `v`. -/
def directionalDerivative (x v : E) :
    Derivation ℂ (SmoothComplexGerm x) (SmoothComplexGerm x) :=
  Derivation.mk' (derivativeLinear x v) fun a b =>
    inductionOn a fun f hf => inductionOn b fun g hg => by
      change ofFun (contDiffAt_directionalDerivative (hf.mul hg) v) =
        ofFun ((hf.mul (contDiffAt_directionalDerivative hg v)).add
          (hg.mul (contDiffAt_directionalDerivative hf v)))
      apply (ofFun_eq_iff _ _).mpr
      filter_upwards [eventually_contDiffAt_one hf, eventually_contDiffAt_one hg] with y hfy hgy
      have h := fderiv_mul (𝕜 := ℝ) hfy.differentiableAt_one hgy.differentiableAt_one
      exact congrArg (fun L : E →L[ℝ] ℂ => L v) h

@[simp]
theorem directionalDerivative_ofFun (v : E) {f : E → ℂ} (hf : ContDiffAt ℝ ∞ f x) :
    directionalDerivative x v (ofFun hf) =
      ofFun (contDiffAt_directionalDerivative hf v) := rfl

/-- Constant directions commute by symmetry of the second derivative. -/
theorem commute_directionalDerivative (v w : E) :
    Commute (directionalDerivative x v).toLinearMap (directionalDerivative x w).toLinearMap := by
  apply LinearMap.ext
  intro a
  induction a using inductionOn with
  | h f hf =>
    change directionalDerivative x v (directionalDerivative x w (ofFun hf)) =
      directionalDerivative x w (directionalDerivative x v (ofFun hf))
    simp only [directionalDerivative_ofFun]
    apply (ofFun_eq_iff _ _).mpr
    have hf₂ := hf.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
    filter_upwards [hf₂.eventually (by simp)] with y hfy
    have hD : DifferentiableAt ℝ (fderiv ℝ f) y :=
      (hfy.fderiv_right (m := 1) (by decide : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt_one
    have h (u : E) : fderiv ℝ (fun z => fderiv ℝ f z u) y =
        (ContinuousLinearMap.apply ℝ ℂ u).comp (fderiv ℝ (fderiv ℝ f) y) :=
      ((ContinuousLinearMap.apply ℝ ℂ u).hasFDerivAt.comp y hD.hasFDerivAt).fderiv
    rw [h w, h v]
    exact hfy.isSymmSndFDerivAt (by simp) v w

end SmoothComplexGerm

end

end Langlands.Analysis
