import Langlands.Shimura.Unitary.HarrisBallFiniteVectors

/-! # Evaluation of weighted polynomials at the origin -/

noncomputable section

open MeasureTheory Langlands.Archimedean

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

local notation "B" => harrisNegativeBallSet r
local notation "D" => HarrisClosedBall r
local notation "L²" => Lp F 2 (ballMeasure r)

variable (W : BallSectionWeight r F) (τ : BallLeviAction r F)
variable (hW : ∀ z, W.toFun z = τ.toFun (ballLeviTrivialization z))

/-- In the invariant trivialization the reflection factors give an inverse weight at each
point of the open ball. -/
theorem BallLeviAction.leftInverse_trivialization {z : Fin r → ℂ} (hz : z ∈ B) :
    Function.LeftInverse (τ.toFun (ballLeviFactor (ballReflection z) 0))
      (τ.toFun (ballLeviTrivialization z)) := by
  have h := τ.map_mul
    (ballLeviFactor_mem_complexLeviSet (ballReflection_preserves hz)
      (harrisNegativeBallSet_subset_closedBall (harrisBallOrigin r).property))
    (ballLeviTrivialization_mem_complexLeviSet hz)
  change τ.toFun (ballLeviFactor (ballReflection z) 0 * ballLeviFactor (ballReflection z) z) = _ at h
  rw [ballLeviFactor_ballReflection_zero_mul_self ((mem_harrisNegativeBallSet_iff z).mp hz),
    τ.map_one] at h
  intro v
  exact DFunLike.congr_fun h.symm v

/-- The origin as a point of the closed ball. -/
abbrev ballClosedOrigin (r : ℕ) : HarrisClosedBall r :=
  ⟨0, harrisNegativeBallSet_subset_closedBall (harrisBallOrigin r).property⟩

private theorem polynomialVector_eval (p : MvPolynomial (Fin r) ℂ) (v : F) (z : D) :
    ballPolynomialVector p v z = MvPolynomial.eval z.val p • v := by
  change ContinuousMap.evalAlgHom ℂ ℂ z (MvPolynomial.aeval ballCoordinate p) • v = _
  rw [MvPolynomial.comp_aeval_apply, ← MvPolynomial.aeval_eq_eval]
  rfl

local notation "C₀" => ballHomogeneousDegree W 0

/-- The degree zero map from coefficients to weighted constant polynomials. -/
def ballWeightedConstants : F →ₗ[ℂ] C₀ :=
  (ballPolynomialToLp W 1).codRestrict C₀ (fun v =>
    (ballHomogeneousDegree_zero W).symm ▸ LinearMap.mem_range_self _ v)

include hW in
theorem ballWeightedConstants_bijective : Function.Bijective (ballWeightedConstants W) := by
  constructor
  · intro v w hvw
    have h : ballWeightedToLp W (ballPolynomialVector 1 v) =
        ballWeightedToLp W (ballPolynomialVector 1 w) := congrArg Subtype.val hvw
    have hf := coeFn_ballWeightedToLp W (ballPolynomialVector 1 v)
    have hg := coeFn_ballWeightedToLp W (ballPolynomialVector 1 w)
    rw [← h] at hg
    have hpos := ballMeasure_pos_of_isOpen (isOpen_harrisNegativeBallSet r)
      ⟨0, (harrisBallOrigin r).property⟩ Set.Subset.rfl
    let : (ae (ballMeasure r)).NeBot := ae_neBot.mpr fun hzero => by
      simp [hzero] at hpos
    have hab : ∀ᵐ z ∂ballMeasure r, z ∈ B ∧
        ballWeightedFunction W (ballPolynomialVector 1 v) z =
          ballWeightedFunction W (ballPolynomialVector 1 w) z :=
      ae_mem_harrisNegativeBallSet.and (hf.symm.trans hg)
    obtain ⟨z, hz, he⟩ := hab.exists
    simp only [ballWeightedFunction_apply_of_mem W _ (harrisNegativeBallSet_subset_closedBall hz),
      polynomialVector_eval, map_one, one_smul, hW] at he
    exact (τ.leftInverse_trivialization hz).injective he
  · intro w
    have hw : (w : L²) ∈ LinearMap.range (ballPolynomialToLp W 1) :=
      (ballHomogeneousDegree_zero W).le w.property
    obtain ⟨v, hv⟩ := hw
    exact ⟨v, Subtype.ext hv⟩

variable [FiniteDimensional ℂ F]

/-- The finite-dimensional space of weighted constants is identified with the coefficient space. -/
def ballWeightedConstantsEquiv : F ≃L[ℂ] C₀ :=
  (LinearEquiv.ofBijective (ballWeightedConstants W)
    (ballWeightedConstants_bijective W τ hW)).toContinuousLinearEquiv

/-- Projecting to constants and undoing the weight gives the bounded origin evaluation. -/
def ballEvaluateOrigin : L² →L[ℂ] F :=
  (ballWeightedConstantsEquiv W τ hW).symm.toContinuousLinearMap.comp
    (ballHomogeneousDegree W 0).orthogonalProjectionOnto

theorem ballEvaluateOrigin_constants (v : F) :
    ballEvaluateOrigin W τ hW (ballPolynomialToLp W 1 v) = v := by
  change (ballWeightedConstantsEquiv W τ hW).symm
    ((ballHomogeneousDegree W 0).orthogonalProjectionOnto (ballWeightedConstants W v : L²)) = v
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact (ballWeightedConstantsEquiv W τ hW).symm_apply_apply v

variable [Nontrivial F] (hirr : τ.IsIrreducibleOnStabilizer)

include hW hirr in
theorem pairwise_isOrtho_ballHomogeneousDegree :
    Pairwise fun i j => (ballHomogeneousDegree W i).IsOrtho (ballHomogeneousDegree W j) := by
  obtain ⟨u, hu, hpow⟩ := exists_unit_phase_injective_pow
  obtain ⟨η, hη, hscalar⟩ := τ.exists_scalar_phase hirr hu
  have hη₀ : η ≠ 0 := norm_ne_zero_iff.mp (by rw [hη]; exact one_ne_zero)
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  exact pairwise_isOrtho_of_isometry_eigenvalues (ballHomogeneousDegree W)
    (ballInducedOperator τ.stabilizerAction (ballPhaseMatrix_preserves hu)) (fun n => η * u ^ n)
    (fun _ _ => ballInducedOperator_phase_homogeneous τ W hW hu hscalar)
    (fun n => mul_ne_zero hη₀ (pow_ne_zero n hu₀)) (fun _ _ h => hpow (mul_left_cancel₀ hη₀ h))

include hirr in
theorem ballEvaluateOrigin_polynomial (p : MvPolynomial (Fin r) ℂ) (v : F) :
    ballEvaluateOrigin W τ hW (ballPolynomialToLp W p v) = ballPolynomialVector p v (ballClosedOrigin r) := by
  simp only [polynomialVector_eval, ballClosedOrigin, MvPolynomial.eval_zero]
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, map_add, hp, hq, map_add, add_smul]
  | monomial α c =>
    have hc : MvPolynomial.monomial α c = c • MvPolynomial.monomial α (1 : ℂ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [MvPolynomial.constantCoeff_monomial, hc, map_smul, LinearMap.smul_apply, map_smul]
    by_cases hα : α = 0
    · subst α
      simpa using congrArg (c • ·) (ballEvaluateOrigin_constants W τ hW v)
    · rw [ite_eq_right hα, zero_smul]
      have horth := pairwise_isOrtho_ballHomogeneousDegree W τ hW hirr
        (fun h => hα ((Finsupp.degree_eq_zero_iff α).mp h))
      have hz := Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
        (horth (ballPolynomialToLp_monomial_mem_ballHomogeneousDegree W α v))
      change c • (ballWeightedConstantsEquiv W τ hW).symm
        ((ballHomogeneousDegree W 0).orthogonalProjectionOnto _) = _
      rw [hz, map_zero, smul_zero]

include hirr in
/-- On uniform limits of vector polynomials, bounded origin evaluation is ordinary evaluation. -/
theorem ballEvaluateOrigin_weightedToLp {f : C(D, F)}
    (hf : f ∈ (ballPolynomials r F).topologicalClosure) :
    ballEvaluateOrigin W τ hW (ballWeightedToLp W f) = f (ballClosedOrigin r) := by
  let l := (ballEvaluateOrigin W τ hW).comp (ballWeightedToLp W)
  let m := ContinuousMap.evalCLM ℂ (ballClosedOrigin r) (M := F)
  have hle : ballPolynomials r F ≤ l.toLinearMap.eqLocus m.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨p, v⟩, rfl⟩
    exact ballEvaluateOrigin_polynomial W τ hW hirr p v
  exact Submodule.topologicalClosure_minimal _ hle (isClosed_eq l.continuous m.continuous) hf

end Langlands.Shimura
