import Langlands.Shimura.Unitary.HarrisBallPolynomialDerivative
import Langlands.Shimura.Unitary.HarrisBallRotation
import Mathlib.Analysis.Calculus.Deriv.Linear

/-! # Differentiation of the weighted polynomial action in invariant `L²` -/

noncomputable section

open Matrix MeasureTheory

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "D" => HarrisClosedBall r
local notation "Q" => C(D, ℂ)
local notation "P" => MvPolynomial (Fin r) ℂ
local notation "R" => MvPolynomial (BallLeviVariable r) ℂ
local notation "L²" => Lp F 2 (ballMeasure r)
local notation "J" => signatureMatrix (r + 1) r

private def scalarVectorMap (v : F) : Q →L[ℂ] C(D, F) :=
  ContinuousLinearMap.compLeftContinuous ℂ D ((ContinuousLinearMap.id ℂ ℂ).smulRight v)

private theorem scalarVectorMap_apply (v : F) (f : Q) (z : D) :
    scalarVectorMap v f z = f z • v :=
  rfl

private theorem scalarVectorMap_aeval (p : P) (v : F) :
    scalarVectorMap v (MvPolynomial.aeval ballCoordinate p) = ballPolynomialVector p v :=
  rfl

private theorem aeval_ballClosedLeviEntries_apply {a : A} (ha : star a * J * a = J)
    (z : D) (q : R) :
    (MvPolynomial.aeval (ballClosedLeviEntries ha) q : Q) z =
      MvPolynomial.eval
        (ballLeviEntries (ballLeviFactor a (ballClosedCoordinates (inv_preserves ha) z).val)) q := by
  change ContinuousMap.evalAlgHom ℂ ℂ z (MvPolynomial.aeval (ballClosedLeviEntries ha) q) = _
  rw [MvPolynomial.comp_aeval_apply, ← MvPolynomial.aeval_eq_eval]
  exact congrArg (fun f => MvPolynomial.aeval f q) (funext (ballClosedLeviEntries_apply ha z))

private theorem ballClosedLeviEntries_aeval_at_one {a : A}
    (h : star a * J * a = J) (h₁ : a = 1) (q : R) :
    MvPolynomial.aeval (ballClosedLeviEntries h) q =
      algebraMap ℂ Q (MvPolynomial.eval (ballLeviEntries (1 : A)) q) := by
  ext z
  simp [aeval_ballClosedLeviEntries_apply, h₁]

private theorem ballClosedCoordinates_at_one {a : A} (h : star a * J * a = J) (h₁ : a = 1) :
    ballClosedCoordinates h = ContinuousMap.id D := by
  ext z
  simp [ballClosedCoordinates, h₁]

/-- The weighted tangent of a polynomial times a constant vector, using a
finite polynomial expression for the regular Levi action. -/
def ballWeightedPolynomialTangent (W : BallSectionWeight r F) {n : ℕ}
    (q : Fin n → R) (T : Fin n → F →L[ℂ] F) (X : A) (p : P) (v : F) : L² :=
  ballPolynomialToLp W (ballPullbackTangent (-X) p) v +
    ∑ i, ballPolynomialToLp W (ballLeviEvaluationTangent X (q i) * p) (T i v)

theorem hasDerivAt_ballInducedOperator_ballPolynomialToLp
    (τ : BallLeviAction r F) (W : BallSectionWeight r F)
    (hW : ∀ z, W.toFun z = τ.toFun (ballLeviTrivialization z)) {n : ℕ}
    (q : Fin n → R) (T : Fin n → F →L[ℂ] F)
    (hT : ∀ a ∈ ballComplexLeviSet r,
      τ.toFun a = ∑ i, MvPolynomial.eval (ballLeviEntries a) (q i) • T i)
    {a : ℝ → A} {X : A} (hm : ∀ t, star (a t) * J * a t = J)
    (h0 : a 0 = 1) (ha : ∀ i j, HasDerivAt (fun t => a t i j) (X i j) 0)
    (hi : ∀ i j, HasDerivAt (fun t => (a t)⁻¹ i j) ((-X) i j) 0)
    (p : P) (v : F) :
    HasDerivAt (fun t => ballInducedOperator τ.stabilizerAction (hm t) (ballPolynomialToLp W p v))
      (ballWeightedPolynomialTangent W q T X p v) 0 := by
  let g (t : ℝ) := ballClosedCoordinates (inv_preserves (hm t))
  let f (t : ℝ) : Q := (MvPolynomial.aeval ballCoordinate p : Q).comp (g t)
  let b (t : ℝ) (i : Fin n) : Q := MvPolynomial.aeval (ballClosedLeviEntries (hm t)) (q i)
  let c (i : Fin n) := MvPolynomial.eval (ballLeviEntries (1 : A)) (q i)
  let u (t : ℝ) (i : Fin n) := scalarVectorMap (T i v) (b t i * f t)
  let pd := ballPullbackTangent (-X) p
  have hg₀ : g 0 = ContinuousMap.id D :=
    ballClosedCoordinates_at_one (inv_preserves (hm 0)) (by simp [h0])
  have hf₀ : f 0 = MvPolynomial.aeval ballCoordinate p := by simp [f, hg₀]
  have hb₀ (i : Fin n) : b 0 i = algebraMap ℂ Q (c i) :=
    ballClosedLeviEntries_aeval_at_one (hm 0) h0 (q i)
  have hf : HasDerivAt f (MvPolynomial.aeval ballCoordinate pd) 0 :=
    hasDerivAt_ballPolynomial_comp_closedCoordinates (fun t => inv_preserves (hm t))
      (by simp [h0]) hi p
  have hu (i : Fin n) : HasDerivAt (fun t => u t i)
      (ballPolynomialVector (ballLeviEvaluationTangent X (q i) * p + MvPolynomial.C (c i) * pd)
        (T i v)) 0 := by
    have hb : HasDerivAt (fun t => b t i)
        (MvPolynomial.aeval ballCoordinate (ballLeviEvaluationTangent X (q i))) 0 :=
      hasDerivAt_ballClosedLeviEntries_aeval hm h0 ha hi (q i)
    have hp : HasDerivAt (fun t => b t i * f t)
        (MvPolynomial.aeval ballCoordinate
          (ballLeviEvaluationTangent X (q i) * p + MvPolynomial.C (c i) * pd)) 0 := by
      simpa only [map_add, map_mul, MvPolynomial.aeval_C, hf₀, hb₀] using hb.fun_mul hf
    rw [← scalarVectorMap_aeval]
    exact ((scalarVectorMap (T i v)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hp
  have hsum := ((ballWeightedToLp W).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) => hu i))
  change HasDerivAt (fun t => ballWeightedToLp W (∑ i, u t i))
    (ballWeightedToLp W (∑ i, ballPolynomialVector
      (ballLeviEvaluationTangent X (q i) * p + MvPolynomial.C (c i) * pd) (T i v))) 0 at hsum
  have hcoeff : ∑ i, c i • T i v = v := by
    have h := hT 1 (by simp [ballComplexLeviSet])
    rw [τ.map_one] at h
    simpa [c] using (DFunLike.congr_fun h v).symm
  have hd : HasDerivAt (fun t => ballWeightedToLp W (∑ i, u t i))
      (ballWeightedPolynomialTangent W q T X p v) 0 := by
    convert hsum using 1
    rw [map_sum]
    simp only [← ballPolynomialToLp_apply, MvPolynomial.C_mul', map_add, LinearMap.add_apply,
      map_smul, LinearMap.smul_apply, Finset.sum_add_distrib]
    simp only [← map_smul (ballPolynomialToLp W pd), ← map_sum (ballPolynomialToLp W pd), hcoeff,
      ballWeightedPolynomialTangent, pd, add_comm]
  apply hd.congr_of_eventuallyEq
  filter_upwards [] with t
  rw [ballPolynomialToLp_apply]
  apply ballInducedOperator_ballWeightedToLp τ W hW (hm t)
  intro z _
  rw [hT _ (ballLeviFactor_mem_complexLeviSet (hm t) (g t z).2)]
  simp only [u, scalarVectorMap_apply, ContinuousMap.sum_apply, ContinuousMap.mul_apply, b, f,
    aeval_ballClosedLeviEntries_apply, ContinuousMap.comp_apply, ballPolynomialVector,
    ContinuousMap.coe_mk, _root_.sum_apply, _root_.smul_apply,
    map_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

theorem ballWeightedPolynomialTangent_mem_iSup (W : BallSectionWeight r F) {n : ℕ}
    (q : Fin n → R) (T : Fin n → F →L[ℂ] F) (X : A) (p : P) (v : F) :
    ballWeightedPolynomialTangent W q T X p v ∈ ⨆ j, ballHomogeneousDegree W j := by
  have h (p' : P) (v' : F) : ballPolynomialToLp W p' v' ∈ ⨆ j, ballHomogeneousDegree W j := by
    rw [iSup_ballHomogeneousDegree, ballPolynomialToLp_apply]
    exact ⟨_, Submodule.subset_span ⟨(p', v'), rfl⟩, rfl⟩
  exact Submodule.add_mem _ (h _ _) (Submodule.sum_mem _ (fun i _ => h _ _))

end Langlands.Shimura
