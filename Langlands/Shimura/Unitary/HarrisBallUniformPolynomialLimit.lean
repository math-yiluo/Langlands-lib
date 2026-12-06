import Langlands.Shimura.Unitary.HarrisBallPolynomialAction

/-! # Uniform polynomial approximation of translated ball polynomials -/

noncomputable section

open Matrix MeasureTheory

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ}

local notation "V" => (Fin r → ℂ)
local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "J" => signatureMatrix (r + 1) r
local notation "B" => harrisNegativeBallSet r
local notation "D" => HarrisClosedBall r

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

private def scalarVector (v : F) (f : C(D, ℂ)) : C(D, F) :=
  (⟨fun c : ℂ => c • v, continuous_id.smul continuous_const⟩ : C(ℂ, F)).comp f

private theorem scalarVector_apply (v : F) (f : C(D, ℂ)) (z : D) :
    scalarVector v f z = f z • v :=
  rfl

private theorem scalarVector_mem_closure (v : F)
    {f : C(D, ℂ)} (hf : f ∈ ballPolynomialAlgebra r) :
    scalarVector v f ∈ (ballPolynomials r F).topologicalClosure := by
  have hc : Continuous (scalarVector (r := r) v) :=
    ContinuousMap.continuous_postcomp ⟨fun c : ℂ => c • v, continuous_id.smul continuous_const⟩
  have hclosed : IsClosed ((ballPolynomials r F).topologicalClosure : Set C(D, F)) :=
    Submodule.isClosed_topologicalClosure _
  apply closure_minimal _ (hclosed.preimage hc) hf
  rintro _ ⟨p, rfl⟩
  change ballPolynomialVector p v ∈ (ballPolynomials r F).topologicalClosure
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(p, v), rfl⟩)

private def substitutedLeviEntries {a : A} (ha : star a * J * a = J) :
    BallLeviVariable r → C(D, ℂ) :=
  Sum.elim
    (fun ij => (ballClosedLeviFactorEntry ha ij.1 ij.2).comp (ballClosedCoordinates (inv_preserves ha)))
    (fun ij => ballClosedLeviFactorEntry (inv_preserves ha) ij.1 ij.2)

private theorem substitutedLeviEntries_mem {a : A} (ha : star a * J * a = J)
    (i : BallLeviVariable r) : substitutedLeviEntries ha i ∈ ballPolynomialAlgebra r := by
  cases i with
  | inl ij =>
    exact ballPolynomialAlgebra_comp
      (ballClosedCoordinates_entry_mem (inv_preserves ha)) (ballClosedLeviFactorEntry_mem ha _ _)
  | inr ij => exact ballClosedLeviFactorEntry_mem (inv_preserves ha) _ _

private theorem substitutedLeviEntries_apply {a : A} (ha : star a * J * a = J)
    (z : D) (hz : z.val ∈ B) (i : BallLeviVariable r) :
    substitutedLeviEntries ha i z =
      ballLeviEntries (ballLeviFactor a (harrisBallCoordinates (a⁻¹, z.val))) i := by
  cases i with
  | inl ij => exact ballClosedLeviFactorEntry_apply ha _ _ (ballClosedCoordinates (inv_preserves ha) z)
  | inr ij =>
    let y := ballClosedCoordinates (inv_preserves ha) z
    have haz : harrisBallCoordinates (a, y.val) = z.val := by
      change harrisBallCoordinates (a, harrisBallCoordinates (a⁻¹, z.val)) = z.val
      simpa only [Matrix.nonsing_inv_nonsing_inv a (det_ne_zero_of_preserves ha).isUnit] using
        harrisBallCoordinates_inv_harrisBallCoordinates (inv_preserves ha) hz
    change ballClosedLeviFactorEntry (inv_preserves ha) ij.1 ij.2 z =
      (ballLeviFactor a y.val)⁻¹ ij.1 ij.2
    rw [ballClosedLeviFactorEntry_apply, inv_ballLeviFactor_eq_of_mem_closedBall ha y.2, haz]

variable (τ : BallLeviAction r F) (W : BallSectionWeight r F)

/-- A translated weighted polynomial has a uniformly approximable representative
in the section coordinates. -/
theorem exists_ballInducedOperator_uniformPolynomialLimit (hτ : τ.IsRegular)
    (hW : ∀ z : Fin r → ℂ, W.toFun z = τ.toFun (ballLeviTrivialization (r := r) z))
    {a : A} (ha : star a * J * a = J)
    (p : MvPolynomial (Fin r) ℂ) (v : F) :
    ∃ f ∈ (ballPolynomials r F).topologicalClosure,
      ballInducedOperator τ.stabilizerAction ha (ballWeightedToLp W (ballPolynomialVector p v)) =
        ballWeightedToLp W f ∧
      ∀ z : D, z.val ∈ B → f z =
        τ.toFun (ballLeviFactor a (ballClosedCoordinates (inv_preserves ha) z).val)
          (ballPolynomialVector p v (ballClosedCoordinates (inv_preserves ha) z)) := by
  obtain ⟨n, q, T, hregular⟩ := hτ
  let g := ballClosedCoordinates (inv_preserves ha)
  let s := substitutedLeviEntries ha
  let p' : C(D, ℂ) := (MvPolynomial.aeval ballCoordinate p).comp g
  let f : C(D, F) := ∑ i, scalarVector (T i v) (p' * MvPolynomial.aeval s (q i))
  have hp' : p' ∈ ballPolynomialAlgebra r :=
    ballPolynomialAlgebra_comp (ballClosedCoordinates_entry_mem (inv_preserves ha))
      (mem_ballPolynomialAlgebra_aeval p)
  have hf : f ∈ (ballPolynomials r F).topologicalClosure := by
    exact Submodule.sum_mem _ (fun i _ => scalarVector_mem_closure (T i v)
      (mul_mem hp' (aeval_mem_ballPolynomialAlgebra s (substitutedLeviEntries_mem ha) (q i))))
  have hformula (z : D) (hz : z.val ∈ B) :
      f z = τ.toFun (ballLeviFactor a (g z).val) (ballPolynomialVector p v (g z)) := by
    have hq (i : Fin n) : MvPolynomial.aeval s (q i) z =
        MvPolynomial.eval (ballLeviEntries (ballLeviFactor a (g z).val)) (q i) := by
      change ContinuousMap.evalAlgHom ℂ ℂ z (MvPolynomial.aeval s (q i)) = _
      rw [MvPolynomial.comp_aeval_apply, ← MvPolynomial.aeval_eq_eval]
      exact congrArg (fun k => MvPolynomial.aeval k (q i))
        (funext (substitutedLeviEntries_apply ha z hz))
    rw [hregular _ (ballLeviFactor_mem_complexLeviSet ha (g z).2)]
    simp only [f, ContinuousMap.sum_apply, scalarVector_apply, ContinuousMap.mul_apply,
      _root_.sum_apply, _root_.smul_apply, hq, ballPolynomialVector, ContinuousMap.coe_mk,
      map_smul, Finset.smul_sum, smul_smul, p', ContinuousMap.comp_apply]
  have heq : ballInducedOperator τ.stabilizerAction ha
      (ballWeightedToLp W (ballPolynomialVector p v)) = ballWeightedToLp W f := by
    let hm := measurePreserving_harrisBallCoordinates (inv_preserves ha)
    apply Lp.ext
    filter_upwards [coeFn_ballInducedOperator τ.stabilizerAction ha
      (ballWeightedToLp W (ballPolynomialVector p v)),
      hm.quasiMeasurePreserving.ae_eq_comp (coeFn_ballWeightedToLp W (ballPolynomialVector p v)),
      coeFn_ballWeightedToLp W f, ae_mem_harrisNegativeBallSet] with z hact hsrc hdst hz
    simp only [Function.comp_apply] at hsrc
    let z' : D := ⟨z, harrisNegativeBallSet_subset_closedBall hz⟩
    have hy : harrisBallCoordinates (a⁻¹, z) ∈ harrisClosedBallSet r := (g z').2
    rw [hact, hsrc, hdst, ballWeightedFunction_apply_of_mem W _ hy,
      ballWeightedFunction_apply_of_mem W _ z'.2, hformula z' hz,
      hW (harrisBallCoordinates (a⁻¹, z)), hW z]
    exact congrArg (fun M : F →L[ℂ] F => M (ballPolynomialVector p v (g z')))
      (τ.trivialization_equivariance ha hz)
  exact ⟨f, hf, heq, hformula⟩

end Langlands.Shimura
