import Langlands.Shimura.Unitary.HarrisBallOrbitIntegral
import Langlands.Shimura.Unitary.HarrisBallPolynomialSpace
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Fractional transformations and uniform polynomial approximation -/

noncomputable section

open Matrix

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ}

local notation "V" => (Fin r → ℂ)
local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "J" => signatureMatrix (r + 1) r
local notation "D" => HarrisClosedBall r
local notation "last" => Fin.last r

/-- The uniform closure of the scalar polynomials on the closed ball. -/
def ballPolynomialAlgebra (r : ℕ) : Subalgebra ℂ C(HarrisClosedBall r, ℂ) :=
  (MvPolynomial.aeval (ballCoordinate (r := r))).range.topologicalClosure

theorem isClosed_ballPolynomialAlgebra :
    IsClosed (ballPolynomialAlgebra r : Set C(D, ℂ)) :=
  Subalgebra.isClosed_topologicalClosure _

theorem mem_ballPolynomialAlgebra_aeval (p : MvPolynomial (Fin r) ℂ) :
    MvPolynomial.aeval ballCoordinate p ∈ ballPolynomialAlgebra r :=
  Subalgebra.le_topologicalClosure _ ⟨p, rfl⟩

theorem ballCoordinate_mem_ballPolynomialAlgebra (i : Fin r) :
    ballCoordinate i ∈ ballPolynomialAlgebra r := by
  simpa only [MvPolynomial.aeval_X] using
    (mem_ballPolynomialAlgebra_aeval (MvPolynomial.X i))

theorem aeval_mem_ballPolynomialAlgebra {ι : Type*} (f : ι → C(D, ℂ))
    (hf : ∀ i, f i ∈ ballPolynomialAlgebra r) (p : MvPolynomial ι ℂ) :
    MvPolynomial.aeval f p ∈ ballPolynomialAlgebra r := by
  let S := ballPolynomialAlgebra r
  let f' (i : ι) : S := ⟨f i, hf i⟩
  have h : S.val (MvPolynomial.aeval f' p) = MvPolynomial.aeval f p :=
    MvPolynomial.comp_aeval_apply f' S.val p
  rw [← h]
  exact (MvPolynomial.aeval f' p).property

private def ballLinearPart (a : A) (i : Fin (r + 1)) : C(D, ℂ) :=
  ∑ j : Fin r, a i j.castSucc • ballCoordinate j

private theorem ballLinearPart_apply (a : A) (i : Fin (r + 1)) (z : D) :
    ballLinearPart a i z = ∑ j : Fin r, a i j.castSucc * z.val j := by
  simp [ballLinearPart, ballCoordinate, smul_eq_mul]

private theorem ballLinearPart_mem (a : A) (i : Fin (r + 1)) :
    ballLinearPart a i ∈ ballPolynomialAlgebra r :=
  Subalgebra.sum_mem _ (fun j _ =>
    Subalgebra.smul_mem _ (ballCoordinate_mem_ballPolynomialAlgebra j) _)

private def ballAffinePart (a : A) (i : Fin (r + 1)) : C(D, ℂ) :=
  ballLinearPart a i + algebraMap ℂ C(D, ℂ) (a i last)

private theorem ballAffinePart_apply (a : A) (i : Fin (r + 1)) (z : D) :
    ballAffinePart a i z = (a *ᵥ ballColumn z.val) i := by
  simp [ballAffinePart, ballLinearPart_apply, mulVec, dotProduct, Fin.sum_univ_castSucc]

private theorem ballAffinePart_mem (a : A) (i : Fin (r + 1)) :
    ballAffinePart a i ∈ ballPolynomialAlgebra r :=
  add_mem (ballLinearPart_mem a i) (Subalgebra.algebraMap_mem _ _)

private theorem norm_ballLinearPart_le (a : A) (i : Fin (r + 1)) :
    ‖ballLinearPart a i‖ ≤ √(∑ j : Fin r, ‖a i j.castSucc‖ ^ 2) := by
  refine (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr fun z => ?_
  rw [ballLinearPart_apply]
  calc
    _ ≤ ∑ j : Fin r, ‖a i j.castSucc * z.val j‖ := norm_sum_le _ _
    _ = ∑ j : Fin r, ‖a i j.castSucc‖ * ‖z.val j‖ := by simp only [norm_mul]
    _ ≤ √(∑ j : Fin r, ‖a i j.castSucc‖ ^ 2) * √(harrisBallNormSq z.val) := by
      simpa only [harrisBallNormSq, Complex.normSq_eq_norm_sq] using
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j : Fin r => ‖a i j.castSucc‖)
          (fun j => ‖z.val j‖)
    _ ≤ _ := by
      have hz := Real.sqrt_le_sqrt z.property
      rw [Real.sqrt_one] at hz
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)

private theorem norm_ballLinearPart_last_lt {a : A} (ha : star a * J * a = J) :
    ‖ballLinearPart a last‖ < ‖a last last‖ := by
  have h := sum_normSq_row_last ha
  simp only [Complex.normSq_eq_norm_sq] at h
  apply (norm_ballLinearPart_le a last).trans_lt
  rw [← Real.sqrt_sq (norm_nonneg (a last last))]
  exact Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith)

/-- A form-preserving matrix has nonzero denominator even on the boundary of the ball. -/
theorem ballDenom_ne_zero_on_closedBall {a : A} (ha : star a * J * a = J)
    {z : V} (hz : z ∈ harrisClosedBallSet r) : ballDenom a z ≠ 0 := by
  have h := ((ballLinearPart a last).norm_coe_le_norm ⟨z, hz⟩).trans_lt
    (norm_ballLinearPart_last_lt ha)
  intro h0
  have he := ballAffinePart_apply a last ⟨z, hz⟩
  change ballAffinePart a last ⟨z, hz⟩ = ballDenom a z at he
  rw [h0] at he
  change ballLinearPart a last ⟨z, hz⟩ + a last last = 0 at he
  rw [eq_neg_of_add_eq_zero_left he, norm_neg] at h
  exact (lt_irrefl _ h)

private def ballClosedDenomInv {a : A} (ha : star a * J * a = J) : C(D, ℂ) where
  toFun z := (ballAffinePart a last z)⁻¹
  continuous_toFun := (ballAffinePart a last).continuous.inv₀ (fun z => by
    rw [ballAffinePart_apply]
    exact ballDenom_ne_zero_on_closedBall ha z.2)

private theorem ballClosedDenomInv_apply {a : A} (ha : star a * J * a = J) (z : D) :
    ballClosedDenomInv ha z = (ballDenom a z.val)⁻¹ := by
  change (ballAffinePart a last z)⁻¹ = _
  rw [ballAffinePart_apply, ballDenom]

private theorem ballClosedDenomInv_mem {a : A} (ha : star a * J * a = J) :
    ballClosedDenomInv ha ∈ ballPolynomialAlgebra r := by
  let d := a last last
  have hrow := norm_ballLinearPart_last_lt ha
  have hdpos : 0 < ‖d‖ := (norm_nonneg _).trans_lt hrow
  have hd : d ≠ 0 := norm_ne_zero_iff.mp hdpos.ne'
  let q := (-d⁻¹) • ballLinearPart a last
  have hq : ‖q‖ < 1 := by
    rw [show ‖q‖ = ‖-d⁻¹‖ * ‖ballLinearPart a last‖ by exact norm_smul _ _,
      norm_neg, norm_inv, inv_mul_lt_iff₀ hdpos, mul_one]
    exact hrow
  have hqmem : q ∈ ballPolynomialAlgebra r :=
    Subalgebra.smul_mem _ (ballLinearPart_mem a last) _
  have hsum : (∑' n : ℕ, q ^ n) ∈ ballPolynomialAlgebra r :=
    tsum_mem isClosed_ballPolynomialAlgebra (fun n => pow_mem hqmem n)
  have he : ballClosedDenomInv ha = d⁻¹ • (∑' n : ℕ, q ^ n) := by
    ext z
    have hqz : ‖q z‖ < 1 := (q.norm_coe_le_norm z).trans_lt hq
    have hsz := (summable_geometric_of_norm_lt_one hq).hasSum.mapL (ContinuousMap.evalCLM ℂ z)
    simp only [ContinuousMap.evalCLM_apply, ContinuousMap.pow_apply] at hsz
    rw [ContinuousMap.smul_apply, ← (hasSum_geometric_of_norm_lt_one hqz).unique hsz]
    change (ballAffinePart a last z)⁻¹ = d⁻¹ * (1 - (-d⁻¹) * ballLinearPart a last z)⁻¹
    change (ballLinearPart a last z + d)⁻¹ = _
    have h1 : 1 - (-d⁻¹) * ballLinearPart a last z = d⁻¹ * (ballLinearPart a last z + d) := by
      field_simp
      ring
    rw [h1, mul_inv, inv_inv, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  rw [he]
  exact Subalgebra.smul_mem _ hsum _

theorem harrisBallCoordinates_mem_closedBall {a : A} (ha : star a * J * a = J)
    {z : V} (hz : z ∈ harrisClosedBallSet r) :
    harrisBallCoordinates (a, z) ∈ harrisClosedBallSet r := by
  have h := one_sub_ballNormSq_harrisBallCoordinates ha (ballDenom_ne_zero_on_closedBall ha hz)
  have hz' : harrisBallNormSq z ≤ 1 := hz
  change harrisBallNormSq (harrisBallCoordinates (a, z)) ≤ 1
  exact sub_nonneg.mp (h.symm ▸ div_nonneg (sub_nonneg.mpr hz') (Complex.normSq_nonneg _))

/-- The fractional map on the compact closed ball. -/
def ballClosedCoordinates {a : A} (ha : star a * J * a = J) : C(D, D) where
  toFun z := ⟨harrisBallCoordinates (a, z.val), harrisBallCoordinates_mem_closedBall ha z.2⟩
  continuous_toFun := continuous_induced_rng.2 (continuousOn_harrisBallCoordinates.comp_continuous
    (continuous_const.prodMk continuous_subtype_val)
    (fun z => (mem_harrisBallCoordinateDomain_iff _ _).mpr (ballDenom_ne_zero_on_closedBall ha z.2)))

theorem ballClosedCoordinates_entry_mem {a : A} (ha : star a * J * a = J) (i : Fin r) :
    (ballCoordinate i).comp (ballClosedCoordinates ha) ∈ ballPolynomialAlgebra r := by
  have h : (ballCoordinate i).comp (ballClosedCoordinates ha) =
      ballAffinePart a i.castSucc * ballClosedDenomInv ha := by
    ext z
    simp [ballCoordinate, ballClosedCoordinates, harrisBallCoordinates_apply, div_eq_mul_inv,
      ballAffinePart_apply, ballClosedDenomInv_apply]
  rw [h]
  exact mul_mem (ballAffinePart_mem a i.castSucc) (ballClosedDenomInv_mem ha)

/-- A continuous self-map with uniformly approximable coordinates preserves uniform
polynomial approximation under substitution. -/
theorem ballPolynomialAlgebra_comp {g : C(D, D)}
    (hg : ∀ i, (ballCoordinate i).comp g ∈ ballPolynomialAlgebra r)
    {f : C(D, ℂ)} (hf : f ∈ ballPolynomialAlgebra r) :
    f.comp g ∈ ballPolynomialAlgebra r := by
  have hc : Continuous (fun p : C(D, ℂ) => p.comp g) :=
    ContinuousMap.compRightAlgHom_continuous ℂ ℂ g
  apply closure_minimal _ (isClosed_ballPolynomialAlgebra.preimage hc) hf
  rintro _ ⟨p, rfl⟩
  change ContinuousMap.compRightAlgHom ℂ ℂ g (MvPolynomial.aeval ballCoordinate p) ∈
    ballPolynomialAlgebra r
  rw [MvPolynomial.comp_aeval_apply]
  exact aeval_mem_ballPolynomialAlgebra _ hg _

/-- An entry of the Levi automorphy factor on the compact closed ball. -/
def ballClosedLeviFactorEntry {a : A} (ha : star a * J * a = J)
    (i j : Fin (r + 1)) : C(D, ℂ) :=
  Fin.lastCases (Fin.lastCases (ballAffinePart a last) (fun _ => 0) j)
    (fun i' => Fin.lastCases 0 (fun j' =>
      algebraMap ℂ C(D, ℂ) (a i'.castSucc j'.castSucc) -
        (ballCoordinate i').comp (ballClosedCoordinates ha) *
          algebraMap ℂ C(D, ℂ) (a last j'.castSucc)) j) i

theorem ballClosedLeviFactorEntry_apply {a : A} (ha : star a * J * a = J)
    (i j : Fin (r + 1)) (z : D) :
    ballClosedLeviFactorEntry ha i j z = ballLeviFactor a z.val i j := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [ballClosedLeviFactorEntry, ballAffinePart_apply, ballLeviFactor, ballFactor,
      ballDenom, ballCoordinate, ballClosedCoordinates]

theorem ballClosedLeviFactorEntry_mem {a : A} (ha : star a * J * a = J)
    (i j : Fin (r + 1)) : ballClosedLeviFactorEntry ha i j ∈ ballPolynomialAlgebra r := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · rw [ballClosedLeviFactorEntry, Fin.lastCases_last, Fin.lastCases_last]
    exact ballAffinePart_mem a last
  · rw [ballClosedLeviFactorEntry, Fin.lastCases_last, Fin.lastCases_castSucc]
    exact zero_mem _
  · rw [ballClosedLeviFactorEntry, Fin.lastCases_castSucc, Fin.lastCases_last]
    exact zero_mem _
  · rw [ballClosedLeviFactorEntry, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    exact sub_mem (Subalgebra.algebraMap_mem _ _)
      (mul_mem (ballClosedCoordinates_entry_mem ha _) (Subalgebra.algebraMap_mem _ _))

/-- The inverse Levi factor of the fractional transformation on the closed ball
is the Levi factor of the inverse transformation at the image point. -/
theorem inv_ballLeviFactor_eq_of_mem_closedBall {a : A} (ha : star a * J * a = J)
    {z : V} (hz : z ∈ harrisClosedBallSet r) :
    (ballLeviFactor a z)⁻¹ = ballLeviFactor a⁻¹ (harrisBallCoordinates (a, z)) := by
  apply Matrix.inv_eq_left_inv
  rw [← ballLeviFactor_mul (ballDenom_ne_zero_on_closedBall ha hz)
    (ballDenom_ne_zero_on_closedBall (inv_preserves ha) (harrisBallCoordinates_mem_closedBall ha hz))]
  have hdet : a.det ≠ 0 := by
    intro h0
    have h := normSq_det_eq_one ha
    rw [h0, map_zero] at h
    exact zero_ne_one h
  rw [Matrix.nonsing_inv_mul _ hdet.isUnit, ballLeviFactor_one]

end Langlands.Shimura
