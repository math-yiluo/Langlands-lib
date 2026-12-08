import Langlands.Representation.RealReductive.UnitaryAlternatingDegree
import Langlands.Representation.RealReductive.UnitaryCartan.WeylDerivatives

/-! # Cancellation of lower-degree terms in the collision derivative -/

open Function MvPolynomial Set Topology
open scoped Classical ContDiff

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

local notation "Angles" => TorusAngles ι n
local notation "Coordinates" => (Σ _i : ι, Fin n)
local notation "Polynomials" => MvPolynomial Coordinates ℝ
local notation "D" => collisionDerivative ι n (0 : Angles)

omit [DecidableEq ι] in
theorem collisionRoots_card_zero :
    (collisionRoots ι n (0 : Angles)).card = blockVandermondeDegree (fun _ : ι => n) := by
  unfold collisionRoots blockVandermondeDegree
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.zero_apply, and_true]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h : Finset.univ.filter (fun k : Fin n => k < l) = Finset.Iio l := by
    ext k
    simp
  rw [h, Fin.card_Iio]
  rfl

private theorem unitaryCollisionOrientation_zero (w : UnitaryWeylGroup ι n) :
    (unitaryCollisionOrientation w (0 : Angles) : ℂ) = unitaryWeylSign w := by
  have h := collisionDerivative_vandermonde_permute w (0 : Angles) (0 : Angles)
  have hw : permuteUnitaryAngles w (0 : Angles) = 0 := rfl
  rw [hw, Complex.real_smul] at h
  exact mul_right_cancel₀ (collisionDerivative_vandermonde_ne_zero (0 : Angles)) h

private def weightedAnglePolynomial (a : Angles → ℂ) (P : Polynomials) (θ : Angles) : ℂ :=
  a θ * (eval (fun q => θ (q.1, q.2)) P : ℝ)

omit [DecidableEq ι] in
private theorem contDiff_weightedAnglePolynomial {a : Angles → ℂ} (ha : ContDiff ℝ ∞ a)
    (P : Polynomials) : ContDiff ℝ ∞ (weightedAnglePolynomial a P) := by
  have hP : ContDiff ℝ ∞ (fun θ : Angles => eval (fun q => θ (q.1, q.2)) P) := by
    induction P using MvPolynomial.induction_on' with
    | monomial d z =>
      simp only [eval_monomial, Finsupp.prod]
      exact contDiff_const.mul (contDiff_prod fun q _ => (contDiff_apply ℝ _ (q.1, q.2)).pow _)
    | add P Q hP hQ =>
      simpa only [map_add] using hP.add hQ
  exact ha.mul (Complex.ofRealCLM.contDiff.comp hP)

/-- Evaluate the collision derivative at zero after multiplying a polynomial
in the angle coordinates by a fixed smooth function. -/
def unitaryWeightedCollisionDerivative (a : Angles → ℂ) (ha : ContDiff ℝ ∞ a) :
    Polynomials →ₗ[ℝ] ℂ where
  toFun P := D (weightedAnglePolynomial a P) 0
  map_add' P Q := by
    have he : weightedAnglePolynomial a (P + Q) =
        weightedAnglePolynomial a P + weightedAnglePolynomial a Q := by
      funext θ
      simp [weightedAnglePolynomial, mul_add]
    rw [he]
    unfold collisionDerivative
    rw [iteratedFDeriv_add_apply
      ((contDiff_weightedAnglePolynomial ha P).contDiffAt.of_le (by simp))
      ((contDiff_weightedAnglePolynomial ha Q).contDiffAt.of_le (by simp))]
    rfl
  map_smul' c P := by
    have he : weightedAnglePolynomial a (c • P) =
        fun θ => (c : ℂ) * weightedAnglePolynomial a P θ := by
      funext θ
      simp [weightedAnglePolynomial, Algebra.smul_def, mul_left_comm]
    rw [he, collisionDerivative_const_mul _ _ (contDiff_weightedAnglePolynomial ha P).contDiffAt,
      Complex.real_smul, RingHom.id_apply]

private theorem unitaryWeightedCollisionDerivative_swap (dec : DecidableEq Coordinates)
    {a : Angles → ℂ}
    (ha : ContDiff ℝ ∞ a) (haW : ∀ w θ, a (permuteUnitaryAngles w θ) = a θ)
    (i : ι) (k l : Fin n) (hkl : k ≠ l) (P : Polynomials) :
    unitaryWeightedCollisionDerivative a ha (rename (@Equiv.swap Coordinates dec ⟨i, k⟩ ⟨i, l⟩) P) =
      -unitaryWeightedCollisionDerivative a ha P := by
  let : DecidableEq Coordinates := dec
  let w : UnitaryWeylGroup ι n := Function.update (fun _ => 1) i (Equiv.swap k l)
  let e := @Equiv.swap Coordinates dec ⟨i, k⟩ ⟨i, l⟩
  have he (q : Coordinates) : e q = ⟨q.1, w q.1 q.2⟩ := by
    rcases q with ⟨j, r⟩
    by_cases hj : j = i
    · subst j
      by_cases hk : r = k
      · subst r
        simp [e, w]
      by_cases hl : r = l
      · subst r
        simp [e, w]
      have h₁ : (⟨i, r⟩ : Coordinates) ≠ ⟨i, k⟩ := by simpa using hk
      have h₂ : (⟨i, r⟩ : Coordinates) ≠ ⟨i, l⟩ := by simpa using hl
      simp [w, e, Equiv.swap_apply_of_ne_of_ne h₁ h₂, Equiv.swap_apply_of_ne_of_ne hk hl]
    · have h₁ : (⟨j, r⟩ : Coordinates) ≠ ⟨i, k⟩ := fun h => hj (congrArg Sigma.fst h)
      have h₂ : (⟨j, r⟩ : Coordinates) ≠ ⟨i, l⟩ := fun h => hj (congrArg Sigma.fst h)
      simp [e, w, hj, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have hperm : weightedAnglePolynomial a (rename e P) =
      weightedAnglePolynomial a P ∘ permuteUnitaryAngles w := by
    funext θ
    have heval : (fun q : Coordinates => θ (q.1, q.2)) ∘ e =
        fun q => permuteUnitaryAngles w θ (q.1, q.2) := by
      funext q
      rw [Function.comp_apply, he q]
      rfl
    simp only [weightedAnglePolynomial, eval_rename, heval, comp_apply, haW w θ]
  have hsign : unitaryWeylSign w = -1 := by
    unfold unitaryWeylSign
    rw [Finset.prod_eq_single i]
    · simp [w, Equiv.Perm.sign_swap hkl]
    · intro j _ hj
      simp [w, hj]
    · simp
  change D (weightedAnglePolynomial a (rename e P)) 0 = -D (weightedAnglePolynomial a P) 0
  have hw : permuteUnitaryAngles w (0 : Angles) = 0 := rfl
  rw [hperm, collisionDerivative_comp_permuteUnitaryAngles w _ isOpen_univ
    (contDiff_weightedAnglePolynomial ha P).contDiffOn (mem_univ _),
    hw, Complex.real_smul, unitaryCollisionOrientation_zero, hsign, neg_one_mul]

/-- The collision derivative at zero annihilates an invariant smooth multiplier
times a polynomial of degree below the number of positive roots. -/
theorem unitaryWeightedCollisionDerivative_eq_zero_of_totalDegree_lt {a : Angles → ℂ}
    (ha : ContDiff ℝ ∞ a) (haW : ∀ w θ, a (permuteUnitaryAngles w θ) = a θ)
    {P : Polynomials} (hP : P.totalDegree < (collisionRoots ι n (0 : Angles)).card) :
    unitaryWeightedCollisionDerivative a ha P = 0 := by
  rw [collisionRoots_card_zero] at hP
  refine linearMap_eq_zero_of_blockAlternating_of_totalDegree_lt (fun _ => n)
    (unitaryWeightedCollisionDerivative a ha) ?_ hP
  intro i k l hkl Q
  exact unitaryWeightedCollisionDerivative_swap _ ha haW i k l hkl Q

end

end Langlands.RealReductive
