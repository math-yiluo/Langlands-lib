import Langlands.Representation.NormalizedIntertwining.Archimedean.RealTranslationFrame
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedTensorGraph
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealLeviTensorInjection
import Langlands.Representation.RealReductive.InductionMultiplication
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # Differentiating paired exterior tensor inclusions -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.RealReductive Langlands.GeneralLinear LeviTensor
open scoped TensorProduct Matrix.Norms.Operator _root_.Topology
open Filter
open private translationFrechet translationHarishChandraEquiv from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationModule
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TranslationFrame
variable {n : ℕ} (u : TranslationFrame n) (p m : ℕ)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
local notation "R" => glReal n

def derivative (a : Mat) : Module.End ℂ (TranslationTensorIndex n p m → ℂ) :=
  (u.pair p m).lieAction (realBlockDirection a)

private theorem curve_eq (X : (R).lieAlgebra) (t : ℝ) :
    expCurve ℝ X.val t = (R).exp (t • X) := by
  apply Units.ext
  change (expCurve ℝ X.val t : Mat) = (↑((R).toUnits ((R).exp (t • X))) : Mat)
  rw [coe_expCurve, RealReductiveGroup.coe_toUnits_exp]
  rfl

theorem slope (a : Mat) (x : TranslationTensorIndex n p m → ℂ) :
    Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (u.action p m (expCurve ℝ a t) x - x))
      (𝓝[≠] 0) (𝓝 (u.derivative p m a x)) := by
  let X : (R).lieAlgebra := ⟨a, by rw [(generalLinearStructure n).1.2.2.2]; trivial⟩
  let π := translationFrechet p m u.perm u.invol
  let e := translationHarishChandraEquiv p m u.perm u.invol
  have h := hasLieDerivativeFrechet_of_mem (HarishChandraSpace.smooth (e.symm x).2) X
  have he (t : ℝ) : expCurve ℝ a t = (R).exp (t • X) := curve_eq X t
  simp only [he]
  change Tendsto _ _ (𝓝 (e (harishChandraLieAction R π ((1 : ℂ) ⊗ₜ[ℝ] X) (e.symm x))))
  rw [harishChandraLieAction_tmul, one_smul]
  exact h

theorem derivative_scalar (z : ℝ) (x : TranslationTensorIndex n p m → ℂ) :
    u.derivative p m (Matrix.diagonal (fun _ => z)) x = 0 := by
  have h := u.slope p m (Matrix.diagonal (fun _ => z)) x
  have hs (t : ℝ) : u.action p m (expCurve ℝ (Matrix.diagonal (fun _ => z)) t) x = x := by
    apply u.action_scalar p m _ (Units.mk0 (Real.exp (t*z) : ℂ)
      (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'))
    ext i j
    rw [complexMatrix_apply, coe_expCurve, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Pi.exp_def, Units.val_mk0, Real.exp_eq_exp_ℝ]
      rfl
    · rw [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hij, Complex.ofReal_zero]
  simp only [hs, sub_self, smul_zero] at h
  exact tendsto_nhds_unique h tendsto_const_nhds
end TranslationFrame

private theorem derivative_tensor_map {X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (f : X ⊗[ℂ] Y →ₗ[ℂ] Z) (A : ℝ → Module.End ℂ X) (B : ℝ → Module.End ℂ Y)
    (C : ℝ → Module.End ℂ Z) (a : Module.End ℂ X) (b : Module.End ℂ Y) (c : Module.End ℂ Z)
    (ha : ∀ x, Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (A t x - x)) (𝓝[≠] 0) (𝓝 (a x)))
    (hb : ∀ y, Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (B t y - y)) (𝓝[≠] 0) (𝓝 (b y)))
    (hc : ∀ z, Tendsto (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ) • (C t z - z)) (𝓝[≠] 0) (𝓝 (c z)))
    (hf : ∀ t x, f (TensorProduct.map (A t) (B t) x) = C t (f x)) (v : X ⊗[ℂ] Y) :
    f (leviTensorSum a b v) = c (f v) := by
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, map_add]
  | tmul x y =>
    have h := tendsto_slope_bilinear (TensorProduct.curry f).toContinuousBilinearMap (ha x) (hb y)
    have he (t) : f (A t x ⊗ₜ[ℂ] B t y) = C t (f (x ⊗ₜ[ℂ] y)) := by
      rw [← TensorProduct.map_tmul, hf]
    simp only [LinearMap.toContinuousBilinearMap_apply, TensorProduct.curry_apply, he] at h
    rw [leviTensorSum_tmul, map_add]
    exact tendsto_nhds_unique h (hc _)

namespace TranslationSplit
open TranslationFrame
variable {n a b : ℕ} (d : TranslationSplit n a b) (u : TranslationFrame n)
  (v : TranslationFrame a) (w : TranslationFrame b) (p q m : ℕ)
local notation "J" => frameInclusion d u v w p q m

def RealTranslationFrameDerivativeStatement : Prop :=
  ∀ (X : Matrix (Fin n) (Fin n) ℝ) (Y : Matrix (Fin a) (Fin a) ℝ) (Z : Matrix (Fin b) (Fin b) ℝ),
    (∀ t, d.Restricts (complexMatrix (expCurve ℝ X t)) (complexMatrix (expCurve ℝ Y t))
      (complexMatrix (expCurve ℝ Z t))) →
    ∀ x, J (leviTensorSum (v.derivative p m Y) (w.derivative q m Z) x) = u.derivative (p+q) m X (J x)

theorem realTranslationFrameDerivative : RealTranslationFrameDerivativeStatement d u v w p q m := by
  intro X Y Z h
  exact derivative_tensor_map J (fun t => v.action p m (expCurve ℝ Y t))
    (fun t => w.action q m (expCurve ℝ Z t)) (fun t => u.action (p+q) m (expCurve ℝ X t))
    (v.derivative p m Y) (w.derivative q m Z) (u.derivative (p+q) m X)
    (v.slope p m Y) (w.slope q m Z) (u.slope (p+q) m X)
    (fun t => d.realTranslationFrame u v w p q m _ _ _ (h t))

#check RealTranslationFrameDerivativeStatement
end TranslationSplit
end Langlands.NormalizedIntertwining.Archimedean
