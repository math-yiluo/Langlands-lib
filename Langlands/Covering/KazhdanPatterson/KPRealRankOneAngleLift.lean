import Langlands.Group.GL.UpperBruhatCells
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonAdjacentCompactCharts
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-! # The real rank-one angle chart on a cover -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean Langlands.GeneralLinear
  Langlands.NormalizedIntertwining.Archimedean RealSwapLandingRankOne Set
open scoped Matrix.Norms.Operator

universe u

private def realExponentialUnit (t : ℝ) : ℝˣ :=
  Units.mk0 (Real.exp t) (Real.exp_pos t).ne'

private theorem continuous_realExponentialUnit : Continuous realExponentialUnit :=
  Units.continuous_iff.mpr ⟨Real.continuous_exp, by
    change Continuous (fun t : ℝ => (Real.exp t)⁻¹)
    have h : Continuous (fun t : ℝ => Real.exp (-t)) := Real.continuous_exp.comp continuous_neg
    simpa only [Real.exp_neg] using h⟩

/-- The positive real coroot at the exponential of its parameter. -/
def realAnglePositiveCoroot {r : ℕ} (i j : Fin r) (t : ℝ) : GeneralLinear r ℝ :=
  Iwasawa.diagonalUnits (adjacentDiagonal ℝ i j (realExponentialUnit t) (realExponentialUnit (-t)))

private theorem adjacentDiagonal_one {r : ℕ} (i j : Fin r) :
    adjacentDiagonal ℝ i j 1 1 = 1 := by
  funext k
  simp [adjacentDiagonal]

private theorem realAnglePositiveCoroot_zero {r : ℕ} (i j : Fin r) :
    realAnglePositiveCoroot i j 0 = 1 := by
  simp [realAnglePositiveCoroot, adjacentDiagonal_one, realExponentialUnit]

private theorem realAnglePositiveCoroot_add {r : ℕ} (i j : Fin r) (s t : ℝ) :
    realAnglePositiveCoroot i j (s + t) = realAnglePositiveCoroot i j s *
      realAnglePositiveCoroot i j t := by
  unfold realAnglePositiveCoroot
  rw [← map_mul]
  congr 1
  funext k
  by_cases hi : k = i
  · simp only [adjacentDiagonal, ite_eq_left hi, Pi.mul_apply]
    exact Units.ext (Real.exp_add s t)
  by_cases hj : k = j
  · simp only [adjacentDiagonal, ite_eq_right hi, ite_eq_left hj, Pi.mul_apply]
    exact Units.ext (by
      change Real.exp (-(s + t)) = Real.exp (-s) * Real.exp (-t)
      rw [neg_add, Real.exp_add])
  · simp [adjacentDiagonal, hi, hj]

private theorem continuous_realAnglePositiveCoroot {r : ℕ} (i j : Fin r) :
    Continuous (realAnglePositiveCoroot i j) := by
  refine (continuous_diagonalUnits r (K := ℝ)).comp ?_
  refine continuous_pi fun k => ?_
  by_cases hi : k = i
  · simpa only [adjacentDiagonal, ite_eq_left hi] using continuous_realExponentialUnit
  by_cases hj : k = j
  · simp only [adjacentDiagonal, ite_eq_right hi, ite_eq_left hj]
    exact continuous_realExponentialUnit.comp continuous_neg
  · simp only [adjacentDiagonal, ite_eq_right hi, ite_eq_right hj]
    exact continuous_const

variable {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {G : Type*} [Group G] [TopologicalSpace G] {p : E →* G}

private theorem exists_realOneParameterLift (hp : IsCoveringMap p) (f : ℝ → G)
    (hf : Continuous f) (h0 : f 0 = 1) (hadd : ∀ s t, f (s + t) = f s * f t) :
    ∃ k : ℝ → E, Continuous k ∧ k 0 = 1 ∧ (∀ t, p (k t) = f t) ∧
      ∀ s t, k (s + t) = k s * k t := by
  obtain ⟨k, ⟨hk0, hk⟩, _⟩ :=
    hp.existsUnique_continuousMap_lifts ⟨f, hf⟩ 0 1 (by simpa using h0.symm)
  have hproj (t : ℝ) : p (k t) = f t := congrFun hk t
  refine ⟨k, k.continuous, hk0, hproj, fun s => ?_⟩
  have heq : (fun t : ℝ => k (s + t)) = fun t => k s * k t := by
    refine hp.eq_of_comp_eq (g₁ := fun t => k (s + t)) (g₂ := fun t => k s * k t)
      (k.continuous.comp (continuous_const.add continuous_id))
      (continuous_const.mul k.continuous) ?_ 0 ?_
    · funext t
      simp only [Function.comp_apply, map_mul, hproj, hadd]
    · simp [hk0]
  exact congrFun heq

private theorem projected_midpoint {r : ℕ} {i j : Fin r} (hij : (j : ℕ) = i + 1) :
    blockRotation r i (Real.pi / 2) =
      Iwasawa.diagonalUnits (adjacentDiagonal ℝ i j (-1) 1) *
        permutation r ℝ (Equiv.swap i j) := by
  have hv := adjacentSignedChart_real_factor hij (θ := Real.pi / 2) (by simp)
  have hzero (hne : i ≠ j) : Matrix.GeneralLinearGroup.transvection i j hne (0 : ℝ) = 1 :=
    Units.ext (Matrix.transvection_zero i j)
  simpa [adjacentSignedChart, cotan, adjacentDiagonal_one, hzero] using hv.symm

private theorem real_angle_matrix_factor {r : ℕ} {i j : Fin r} (hij : (j : ℕ) = i + 1)
    {θ : ℝ} (hθ : 0 < Real.sin θ) :
    blockRotation r i (Real.pi / 2) * Matrix.GeneralLinearGroup.transvection i j
        (by omega) (cotan θ) =
      Matrix.GeneralLinearGroup.transvection i j (by omega) (-Real.cos θ * Real.sin θ) *
        (realAnglePositiveCoroot i j (Real.log (Real.sin θ)) * blockRotation r i θ) := by
  rw [projected_midpoint hij, mul_assoc]
  let R : ℝˣ := Units.mk0 (Real.sin θ)⁻¹ (inv_ne_zero hθ.ne')
  have hR : (R : ℝ) = (Real.sin θ)⁻¹ := rfl
  have hh : realExponentialUnit (Real.log (Real.sin θ)) = R⁻¹ := by
    apply Units.ext
    change Real.exp (Real.log (Real.sin θ)) = ((Real.sin θ)⁻¹)⁻¹
    rw [Real.exp_log hθ, inv_inv]
  have hh' : realExponentialUnit (-Real.log (Real.sin θ)) = R := by
    apply Units.ext
    change Real.exp (-Real.log (Real.sin θ)) = (Real.sin θ)⁻¹
    rw [Real.exp_neg, Real.exp_log hθ]
  have hv : -cotan θ / (R : ℝ) ^ 2 = -Real.cos θ * Real.sin θ := by
    rw [hR, cotan]
    field_simp
  rw [realAnglePositiveCoroot, hh, hh', ← hv]
  exact adjacentSignedChart_real_factor hij hθ.ne'

/-- A continuous lift of the upper root subgroup gives the real signed Weyl chart in lifted
positive torus and rotation coordinates. The two lifted one-parameter subgroups start at one. -/
def KPRealRankOneAngleLiftStatement : Prop :=
  ∀ (r : ℕ) {i j : Fin r} (hij : (j : ℕ) = i + 1)
    (E : Type u) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (p : E →* GeneralLinear r ℝ), IsCoveringMap p →
    ∀ x : ℝ → E, Continuous x → x 0 = 1 →
      (∀ a, p (x a) = Matrix.GeneralLinearGroup.transvection i j (by omega) a) →
      ∃ (k a : ℝ → E), Continuous k ∧ k 0 = 1 ∧
        (∀ t, p (k t) = blockRotation r i t) ∧ (∀ s t, k (s + t) = k s * k t) ∧
        Continuous a ∧ a 0 = 1 ∧ (∀ t, p (a t) = realAnglePositiveCoroot i j t) ∧
        (∀ s t, a (s + t) = a s * a t) ∧
        ∀ θ ∈ Ioo 0 Real.pi, k (Real.pi / 2) * x (cotan θ) =
          x (-Real.cos θ * Real.sin θ) * (a (Real.log (Real.sin θ)) * k θ)

/-- The matrix factorization lifts on the entire angle interval by uniqueness at its midpoint. -/
theorem kpRealRankOneAngleLift : KPRealRankOneAngleLiftStatement.{u} := by
  intro r i j hij E _ _ _ p hp x hx hx0 hxproj
  obtain ⟨k, hk, hk0, hkproj, hkadd⟩ :=
    exists_realOneParameterLift hp (blockRotation r i) (continuous_blockRotation r i)
      (RealBlockRotation.blockRotation_zero r i) (RealBlockRotation.blockRotation_add r i)
  obtain ⟨a, ha, ha0, haproj, haadd⟩ :=
    exists_realOneParameterLift hp (realAnglePositiveCoroot i j)
      (continuous_realAnglePositiveCoroot i j) (realAnglePositiveCoroot_zero i j)
      (realAnglePositiveCoroot_add i j)
  refine ⟨k, a, hk, hk0, hkproj, hkadd, ha, ha0, haproj, haadd, ?_⟩
  let L : ℝ → E := fun θ => k (Real.pi / 2) * x (cotan θ)
  let R : ℝ → E := fun θ =>
    x (-Real.cos θ * Real.sin θ) * (a (Real.log (Real.sin θ)) * k θ)
  have hcot : ContinuousOn cotan (Ioo 0 Real.pi) :=
    Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn
      (fun _ ht => (sin_pos_of_mem_Ioo ht).ne')
  have hlog : ContinuousOn (fun θ => Real.log (Real.sin θ)) (Ioo 0 Real.pi) :=
    fun _ ht => ((Real.continuousAt_log (sin_pos_of_mem_Ioo ht).ne').comp
      Real.continuous_sin.continuousAt).continuousWithinAt
  have hL : ContinuousOn L (Ioo 0 Real.pi) :=
    continuousOn_const.mul (hx.comp_continuousOn hcot)
  have hR : ContinuousOn R (Ioo 0 Real.pi) :=
    (hx.comp (Real.continuous_cos.neg.mul Real.continuous_sin)).continuousOn.mul
      ((ha.comp_continuousOn hlog).mul hk.continuousOn)
  have hproj : EqOn (p ∘ L) (p ∘ R) (Ioo 0 Real.pi) := by
    intro θ hθ
    simpa only [L, R, Function.comp_apply, map_mul, hxproj, hkproj, haproj]
      using real_angle_matrix_factor hij (sin_pos_of_mem_Ioo hθ)
  have hmid : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hmidEq : L (Real.pi / 2) = R (Real.pi / 2) := by
    simp [L, R, cotan, hx0, ha0]
  exact hp.eqOn_of_comp_eqOn (convex_Ioo 0 Real.pi).isPreconnected hL hR hproj hmid hmidEq

end Langlands.KazhdanPatterson
