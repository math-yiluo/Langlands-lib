import Langlands.Shimura.Coefficients.AlgebraicDifferential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic

/-! # Evaluation and first-order jets of complex-valued real curves -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open AlgebraInvolution
open scoped TensorProduct

/-- The subalgebra of complex-valued functions differentiable at the origin. -/
def complexCoefficientCurves : Subalgebra ℂ (ℝ → ℂ) where
  carrier := {f | DifferentiableAt ℝ f 0}
  mul_mem' hf hg := hf.mul hg
  add_mem' hf hg := hf.add hg
  zero_mem' := differentiableAt_const (c := (0 : ℂ))
  one_mem' := differentiableAt_const (c := (1 : ℂ))
  algebraMap_mem' c := differentiableAt_const (c := c)

/-- The ring of complex-valued real curves differentiable at zero. -/
abbrev ComplexCoefficientCurve := ↥complexCoefficientCurves

namespace ComplexCoefficientCurve

instance (priority := 900) instAlgebraBase {K : Type*} [CommRing K] [Algebra K ℂ] :
    Algebra K ComplexCoefficientCurve := Algebra.compHom _ (algebraMap K ℂ)

instance {K : Type*} [CommRing K] [Algebra K ℂ] : IsScalarTower K ℂ ComplexCoefficientCurve :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- Evaluation of a curve is a complex algebra homomorphism. -/
def eval (t : ℝ) : ComplexCoefficientCurve →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : ℝ => ℂ) t).comp complexCoefficientCurves.val

@[simp] theorem eval_apply (t : ℝ) (f : ComplexCoefficientCurve) : eval t f = f.val t := rfl

/-- Taking the value and derivative at zero is a homomorphism to the dual numbers. -/
def jet : ComplexCoefficientCurve →ₐ[ℂ] DualRing ℂ where
  toFun f := DualRing.mk (f.val 0) (deriv f.val 0)
  map_zero' := DualRing.ext (by simp) (by simp)
  map_one' := DualRing.ext (by simp) (by simp)
  map_add' f g := DualRing.ext (by simp) (by
    simp only [DualRing.snd_mk, DualRing.snd_add]
    exact (f.property.hasDerivAt.add g.property.hasDerivAt).deriv)
  map_mul' f g := DualRing.ext (by simp) (by
    simp only [DualRing.snd_mk, DualRing.snd_mul, DualRing.fst_mk]
    change deriv (f.val * g.val) 0 = _
    simpa only [add_comm, mul_comm] using (f.property.hasDerivAt.mul g.property.hasDerivAt).deriv)
  commutes' c := DualRing.ext (by simp) (by
    simp [show (algebraMap ℂ ComplexCoefficientCurve c).val = (fun _ => c) from rfl])

@[simp] theorem fst_jet (f : ComplexCoefficientCurve) : DualRing.fst (jet f) = f.val 0 := by
  simp [jet]

@[simp] theorem snd_jet (f : ComplexCoefficientCurve) : DualRing.snd (jet f) = deriv f.val 0 := by
  simp [jet]

/-- Differentiating a scalar coefficient of a tensor of curves extracts its dual-number
coefficient after applying the jet homomorphism. -/
theorem hasDerivAt_tensorEval {K W : Type*} [CommRing K] [Algebra K ℂ]
    [AddCommGroup W] [Module K W] (z : ComplexCoefficientCurve ⊗[K] W) (ℓ : ℂ ⊗[K] W →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => ℓ (((eval t).restrictScalars K).toLinearMap.rTensor W z))
      (ℓ (dualSnd W ((jet.restrictScalars K).toLinearMap.rTensor W z))) 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul f w =>
    have heq (c : ℂ) : ℓ (c ⊗ₜ[K] w) = c * ℓ ((1 : ℂ) ⊗ₜ[K] w) := by
      rw [← smul_eq_mul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, AlgHom.restrictScalars_apply,
      dualSnd_tmul, eval_apply, snd_jet]
    convert f.property.hasDerivAt.mul_const (ℓ ((1 : ℂ) ⊗ₜ[K] w)) using 1
    · exact funext fun t => heq (f.val t)
    · exact heq (deriv f.val 0)
  | add z w hz hw =>
    convert hz.add hw using 1
    · funext t
      simp only [map_add, Pi.add_apply]
    · simp only [map_add]

/-- Naturality of an algebraic action identifies its scalar derivatives on a curve of
points with the action on the first-order jet of that curve. -/
theorem hasDerivAt_act_pointsMap {K A W : Type} [CommRing K] [Algebra K ℂ]
    [Ring A] [Algebra K A] [AddCommGroup W] [Module K W]
    {σ : AlgebraInvolution K A} (ρ : σ.AlgebraicRepresentation W)
    (g : σ.Points ComplexCoefficientCurve) (w : ℂ ⊗[K] W) (ℓ : ℂ ⊗[K] W →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t => ℓ (ρ.act ℂ (σ.pointsMap ((eval t).restrictScalars K) g) w))
      (ℓ (dualSnd W (ρ.act (DualRing ℂ) (σ.pointsMap (jet.restrictScalars K) g) (dualIncl W w)))) 0 := by
  let c := (Algebra.ofId ℂ ComplexCoefficientCurve).restrictScalars K
  let z := ρ.act ComplexCoefficientCurve g (c.toLinearMap.rTensor W w)
  have he (t : ℝ) : ((eval t).restrictScalars K).toLinearMap.rTensor W (c.toLinearMap.rTensor W w) = w := by
    rw [← LinearMap.rTensor_comp_apply]
    exact LinearMap.rTensor_id_apply W ℂ w
  have hj : (jet.restrictScalars K).toLinearMap.rTensor W
      (c.toLinearMap.rTensor W w) = dualIncl W w := by
    rw [← LinearMap.rTensor_comp_apply]
    have hc : (jet.restrictScalars K).toLinearMap.comp c.toLinearMap =
        (DualRing.inl (R := K) (S := ℂ)).toLinearMap := by
      apply LinearMap.ext
      intro a
      exact jet.commutes a
    rw [hc, rTensor_inl_eq_dualIncl]
  have hEval (t : ℝ) : ((eval t).restrictScalars K).toLinearMap.rTensor W z =
      ρ.act ℂ (σ.pointsMap ((eval t).restrictScalars K) g) w := by
    rw [← ρ.naturality, he]
  have hJet : (jet.restrictScalars K).toLinearMap.rTensor W z =
      ρ.act (DualRing ℂ) (σ.pointsMap (jet.restrictScalars K) g) (dualIncl W w) := by
    rw [← ρ.naturality, hj]
  simpa only [hEval, hJet] using hasDerivAt_tensorEval z ℓ

end ComplexCoefficientCurve

end Langlands.Shimura
