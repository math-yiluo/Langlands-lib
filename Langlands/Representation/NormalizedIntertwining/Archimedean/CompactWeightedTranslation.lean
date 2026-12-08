import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic
import Langlands.Geometry.Manifold.SmoothGroupParametricIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Smooth weighted translates over a compact parameter space -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.Geometry.Manifold

variable {F : Type} [RCLike F] {n : ℕ}
  {K : Type*} [TopologicalSpace K] [MeasurableSpace K]

local notation "GL" => Langlands.GeneralLinear n F
local notation "M" => Matrix (Fin n) (Fin n) F
local notation "I" => matrixModel F n

/-- Average the left translates of a function over a continuous compact family of group
elements, with a complex weight. -/
def compactWeightedTranslate (ν : Measure K) (c : C(K, ℂ)) (j : K → GL)
    (f : GL → ℂ) (a : GL) : ℂ :=
  ∫ q, c q * f (j q * a) ∂ν

variable [CompactSpace K] [BorelSpace K] (ν : Measure K) [IsFiniteMeasure ν]
  (c : C(K, ℂ))

private theorem integrable_weightedTranslate {j : K → GL} (hj : Continuous j)
    {f : GL → ℂ} (hf : Continuous f) (a : GL) :
    Integrable (fun q => c q * f (j q * a)) ν := by
  have h : Continuous (fun q => c q * f (j q * a)) :=
    continuous_mul.comp₂ c.continuous (hf.comp (hj.mul continuous_const))
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Weighted averaging over a compact family of left translates preserves smoothness and
commutes with right differentiation. -/
theorem compactWeightedTranslate_smooth {j : K → GL} (hj : Continuous j)
    {f : GL → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (compactWeightedTranslate ν c j f) ∧
      ∀ X : M, rightDerivative I X (compactWeightedTranslate ν c j f) =
        compactWeightedTranslate ν c j (rightDerivative I X f) := by
  let Φ : List M → K → GL → ℂ := fun w q a =>
    c q * iteratedRightDerivative F w f (j q * a)
  have hs : ∀ w, ContMDiff I 𝓘(ℝ, ℂ) ∞ (iteratedRightDerivative F w f) :=
    contMDiff_iteratedRightDerivative hf
  have hjoint (w : List M) : Continuous fun p : GL × K => Φ w p.2 p.1 :=
    continuous_mul.comp₂ (c.continuous.comp continuous_snd)
      ((hs w).continuous.comp ((hj.comp continuous_snd).mul continuous_fst))
  have h := contMDiff_integral_of_dominated_invariantDerivatives (E := M) (G := GL)
    (μ := ν) (f := Φ) (fun X w => X :: w)
    (fun w q =>
      ((c q • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).contDiff.contMDiff.comp
        ((hs w).comp contMDiff_mul_left))
    (fun w q X => by
      change M at X
      have hleft : ContMDiff I 𝓘(ℝ, ℂ) ∞
          (fun a => iteratedRightDerivative F w f (j q * a)) :=
        (hs w).comp contMDiff_mul_left
      change rightDerivative I X (c q • (fun a => iteratedRightDerivative F w f (j q * a))) =
        Φ (X :: w) q
      rw [rightDerivative_smul hleft]
      funext a
      exact congrArg (fun z : ℂ => c q * z)
        (groupDirectionalValue_leftTranslation I X (j q) (iteratedRightDerivative F w f) a))
    (fun w a => (integrable_weightedTranslate ν c hj (hs w).continuous a).aestronglyMeasurable)
    (fun w a => by
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
        (((hjoint w).comp (Continuous.prodMk_right a)).continuousOn)
      refine ⟨_, isCompact_univ.eventually_forall_of_forall_eventually
        (P := fun b q => ‖Φ w q b‖ < C + 1) (fun q _ => ?_), fun _ => C + 1,
        integrable_const _, fun q b hb => (hb q (mem_univ q)).le⟩
      exact ((continuous_norm.comp (hjoint w)).continuousAt.eventually_lt continuousAt_const
        ((hC q (mem_univ q)).trans_lt (lt_add_one C))))
  exact ⟨h.1 [], fun X => h.2 [] X⟩

set_option maxHeartbeats 600000 in
/-- Weighted averaging as a linear map on a space realized by continuous functions. -/
def compactWeightedRealization {V : Type*} [AddCommGroup V] [Module ℂ V]
    {j : K → GL} (hj : Continuous j) (E : V →ₗ[ℂ] (GL → ℂ)) (hE : ∀ v, Continuous (E v)) :
    V →ₗ[ℂ] (GL → ℂ) where
  toFun v := compactWeightedTranslate ν c j (E v)
  map_add' v w := by
    funext a
    simp only [compactWeightedTranslate, map_add, Pi.add_apply, mul_add]
    exact integral_add (integrable_weightedTranslate ν c hj (hE v) a)
      (integrable_weightedTranslate ν c hj (hE w) a)
  map_smul' d v := by
    funext a
    simp only [compactWeightedTranslate, RingHom.id_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul d]
    congr 1
    funext q
    ring

end Langlands.NormalizedIntertwining.Archimedean
