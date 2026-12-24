import Langlands.Endoscopy.EllipticSL2.RealCharacter
import Langlands.Representation.Plancherel.RationalOrbitSmoothFunctions
import Mathlib.RingTheory.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # Angular coordinates for smooth tests on the real norm-one torus -/

noncomputable section

open scoped ContDiff
open Langlands.Plancherel

namespace Langlands.Endoscopy.EllipticSL2

open RealSheets

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact
attribute [local instance high] torusTopology

private local instance : IsModuleTopology ℝ ℂ := isModuleTopologyOfFiniteDimensional

variable (d : ℝ) [Fact (¬ IsSquare d)]

private def circleMap : Torus d →* (Unit → Circle) where
  toFun z _ := ⟨complexCoordinates d z.val.val, by
    apply mem_sphere_zero_iff_norm.mpr
    have h : Algebra.norm ℝ z.val.val = 1 :=
      congrArg Units.val (show Units.map (Algebra.norm ℝ (S := Extension d)) z.val = 1 from
        z.property)
    rw [← Algebra.norm_eq_of_algEquiv (complexCoordinates d), Algebra.norm_complex_apply,
      Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (complexCoordinates d z.val.val)]⟩
  map_one' := by
    funext i
    apply Circle.ext
    exact map_one (complexCoordinates d)
  map_mul' z w := by
    funext i
    apply Circle.ext
    exact map_mul (complexCoordinates d) z.val.val w.val.val

private theorem circleMap_bijective : Function.Bijective (circleMap d) := by
  constructor
  · intro x y he
    exact Subtype.ext (Units.ext ((complexCoordinates d).injective
      (congrArg (fun w : Circle => (w : ℂ)) (congrFun he ()))))
  · intro w
    let u := Units.map (complexCoordinates d).symm.toMonoidHom (Circle.toUnits (w ()))
    have hu : u ∈ Torus d := by
      apply Units.ext
      change Algebra.norm ℝ ((complexCoordinates d).symm (w () : ℂ)) = 1
      rw [Algebra.norm_eq_of_algEquiv, Algebra.norm_complex_apply, Circle.normSq_coe]
    refine ⟨⟨u,hu⟩, ?_⟩
    funext i
    apply Circle.ext
    exact (complexCoordinates d).apply_symm_apply (w i : ℂ)

/-- The real elliptic torus in the one-coordinate model for torus Fourier analysis. -/
def realTorusCircle : Torus d ≃ₜ* (Unit → Circle) :=
  let e := MulEquiv.ofBijective (circleMap d) (circleMap_bijective d)
  have h : Continuous e := by
    have hc : Continuous (complexCoordinates d) :=
      IsModuleTopology.continuous_of_linearMap (complexCoordinates d).toLinearMap
    exact continuous_pi fun _ =>
      (hc.comp (Units.continuous_val.comp (torus_val_continuous d))).subtype_mk _
  { toMulEquiv := e
    continuous_toFun := h
    continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) h }

theorem realTorusCircle_apply (z : Torus d) (i : Unit) :
    (realTorusCircle d z i : ℂ) = complexCoordinates d z.val.val := rfl

private def toPlane : ℂ →ₗ[ℝ] ℝ × ℝ where
  toFun w := (((complexCoordinates d).symm w).re, ((complexCoordinates d).symm w).im)
  map_add' x y := by rw [map_add]; rfl
  map_smul' r x := congrArg (fun w : Extension d => (w.re,w.im))
    (map_smul (complexCoordinates d).symm.toLinearMap r x)

private def fromPlane : ℝ × ℝ →ₗ[ℝ] ℂ where
  toFun p := complexCoordinates d ⟨p.1,p.2⟩
  map_add' p q := map_add (complexCoordinates d) (⟨p.1,p.2⟩ : Extension d) (⟨q.1,q.2⟩ : Extension d)
  map_smul' c p := map_smul (complexCoordinates d).toLinearMap c (⟨p.1,p.2⟩ : Extension d)

private theorem exp_arg (w : Circle) : Circle.exp (w : ℂ).arg = w := by
  apply Circle.ext
  rw [Circle.coe_exp]
  simpa using Complex.norm_mul_exp_arg_mul_I (w : ℂ)

private theorem smooth_arg : ContDiffOn ℝ ∞ Complex.arg Complex.slitPlane := by
  rw [show Complex.arg = Complex.im ∘ Complex.log by ext x; exact (Complex.log_im x).symm]
  intro z hz
  exact (Complex.imCLM.contDiff.contDiffAt.comp z
    ((Complex.contDiffAt_log hz).restrict_scalars ℝ)).contDiffWithinAt

theorem mem_torusTests_iff_smooth_circle (g : Torus d → ℂ) :
    g ∈ torusTests d ↔ IsSmoothFiniteTorusFunction (g ∘ (realTorusCircle d).symm) := by
  constructor
  · rintro ⟨_, G, hG, rfl⟩
    let E : (Unit → ℝ) → ℂ := fun t => Complex.exp ((t () : ℂ) * Complex.I)
    have hE : ContDiff ℝ ∞ E :=
      Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Unit => ℝ) ())).mul
          contDiff_const)
    have he (w : Unit → Circle) :
        toPlane d (w () : ℂ) = (((realTorusCircle d).symm w).val.val.re,
          ((realTorusCircle d).symm w).val.val.im) := by
      obtain ⟨z,rfl⟩ := (realTorusCircle d).surjective w
      rw [ContinuousMulEquiv.symm_apply_apply, realTorusCircle_apply]
      change (((complexCoordinates d).symm _).re, ((complexCoordinates d).symm _).im) = _
      rw [AlgEquiv.symm_apply_apply]
    unfold IsSmoothFiniteTorusFunction
    convert hG.comp ((toPlane d).toContinuousLinearMap.contDiff.comp hE) using 1
    funext t
    exact congrArg G (he (finiteTorusExp t)).symm
  · intro hg
    apply (mem_tests_iff_local (coords_continuous d) g).mpr
    refine ⟨HasCompactSupport.of_compactSpace _, ?_⟩
    intro z _
    let a := realTorusCircle d z ()
    let R : ℝ × ℝ → ℂ := fun p => fromPlane d p / (a : ℂ)
    have hR : ContDiff ℝ ∞ R := (fromPlane d).toContinuousLinearMap.contDiff.div_const _
    let U := R ⁻¹' Complex.slitPlane
    let t : ℝ × ℝ → Unit → ℝ := fun p _ => (R p).arg + (a : ℂ).arg
    have ht : ContDiffOn ℝ ∞ t U := contDiffOn_pi.mpr fun _ =>
      (smooth_arg.comp hR.contDiffOn (fun _ h => h)).add contDiffOn_const
    refine ⟨U, ((g ∘ (realTorusCircle d).symm) ∘ finiteTorusExp) ∘ t,
      Complex.isOpen_slitPlane.preimage hR.continuous, ?_,
      ContDiff.comp_contDiffOn hg ht, ?_⟩
    · change ((a : ℂ) / (a : ℂ)) ∈ Complex.slitPlane
      rw [div_self a.coe_ne_zero]
      exact Complex.one_mem_slitPlane
    · intro w _
      have he : finiteTorusExp (t (w.val.val.re,w.val.val.im)) = realTorusCircle d w := by
        funext i
        change Circle.exp (((realTorusCircle d w i / a : Circle) : ℂ).arg + (a : ℂ).arg) = _
        rw [Circle.exp_add, exp_arg, exp_arg, div_mul_cancel]
      simp only [Function.comp_apply, he, ContinuousMulEquiv.symm_apply_apply]

end Langlands.Endoscopy.EllipticSL2
