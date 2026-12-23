import Langlands.Endoscopy.Weighted.GradedSubstitution

/-! # Linearizing a tame action on weighted polynomial coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.GradedSubstitution
open MvPolynomial

set_option maxHeartbeats 700000

variable {σ k Γ : Type*} [Field k] [Group Γ] {w : σ → ℕ}
  (ρ : Γ →* (MvPolynomial σ k →ₐ[k] MvPolynomial σ k))

/-- The action of each element preserves every weighted homogeneous piece. -/
def PreservesWeights (w : σ → ℕ) : Prop :=
  ∀ (g : Γ) (n : ℕ) (p : MvPolynomial σ k),
    IsWeightedHomogeneous w p n → IsWeightedHomogeneous w (ρ g p) n

section Average
variable [Fintype Γ]

/-- Average the ordinary linear projection over the finite group. -/
def projection : MvPolynomial σ k →ₗ[k] MvPolynomial σ k :=
  (Fintype.card Γ : k)⁻¹ • ∑ g : Γ,
    (ρ g⁻¹).toLinearMap.comp ((homogeneousComponent 1).comp (ρ g).toLinearMap)

lemma projection_apply (p : MvPolynomial σ k) :
    projection ρ p = (Fintype.card Γ : k)⁻¹ • ∑ g : Γ,
      ρ g⁻¹ (homogeneousComponent 1 (ρ g p)) := by
  simp [projection, LinearMap.sum_apply]

lemma projection_equivariant (g : Γ) (p : MvPolynomial σ k) :
    projection ρ (ρ g p) = ρ g (projection ρ p) := by
  rw [projection_apply, projection_apply, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ ?_
  intro a
  change ρ a⁻¹ (homogeneousComponent 1 (ρ a (ρ g p))) =
    ρ g (ρ (a * g)⁻¹ (homogeneousComponent 1 (ρ (a * g) p)))
  change _ = (ρ g * ρ (a * g)⁻¹) (homogeneousComponent 1 (ρ (a * g) p))
  rw [← map_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, map_mul]
  rfl

lemma projection_linear (p : MvPolynomial σ k) :
    aeval (R := k) (fun i => projection ρ (X i)) (homogeneousComponent 1 p) =
      projection ρ (homogeneousComponent 1 p) := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [homogeneousComponent_eq_zero 1 _ (by simp), map_zero, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i _ => rw [linear_mul_X, ← smul_eq_C_mul, map_smul, map_smul, aeval_X]

variable {ρ}

omit [Fintype Γ] in
lemma PreservesWeights.no_constant (h : PreservesWeights ρ w) (hw : ∀ i, 0 < w i)
    (g : Γ) (i : σ) : constantCoeff (ρ g (X i)) = 0 := by
  rw [constantCoeff_eq]
  exact (h g _ _ (isWeightedHomogeneous_X k w i)).coeff_eq_zero 0
    (by rw [map_zero]; exact (hw i).ne)

lemma PreservesWeights.projection_weight (h : PreservesWeights ρ w) {n : ℕ}
    {p : MvPolynomial σ k} (hp : IsWeightedHomogeneous w p n) :
    IsWeightedHomogeneous w (projection ρ p) n := by
  rw [projection_apply, ← mem_weightedHomogeneousSubmodule]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ =>
    h g⁻¹ _ _ (linear_weight (h g _ _ hp)))

lemma PreservesWeights.projection_of_linear (h : PreservesWeights ρ w) (hw : ∀ i, 0 < w i)
    (p : MvPolynomial σ k) : projection ρ (homogeneousComponent 1 p) = projection ρ p := by
  rw [projection_apply, projection_apply]
  congr 1
  exact Finset.sum_congr rfl fun g _ => congrArg (ρ g⁻¹) (linear_subst _ (h.no_constant hw g) p)

lemma PreservesWeights.linear_projection (h : PreservesWeights ρ w) (hw : ∀ i, 0 < w i)
    (hu : IsUnit (Nat.card Γ : k)) (p : MvPolynomial σ k) :
    homogeneousComponent 1 (projection ρ p) = homogeneousComponent 1 p := by
  rw [projection_apply, map_smul, map_sum]
  have he (g : Γ) : homogeneousComponent 1 (ρ g⁻¹ (homogeneousComponent 1 (ρ g p))) =
      homogeneousComponent 1 p := by
    rw [linear_subst _ (h.no_constant hw g⁻¹)]
    change homogeneousComponent 1 ((ρ g⁻¹ * ρ g) p) = _
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  rw [Nat.card_eq_fintype_card] at hu
  simp_rw [he]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_mul_cancel₀ hu.ne_zero, one_smul]

end Average

variable {ρ}

/-- A coordinate change preserving weights intertwines the group action with its
linear part on variables, with identity differential at the origin. -/
theorem PreservesWeights.linearize [Finite Γ] [Finite σ] (h : PreservesWeights ρ w)
    (hw : ∀ i, 0 < w i) (hu : IsUnit (Nat.card Γ : k)) :
    ∃ e : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k,
      Tangent w (fun i => e (X i)) ∧
      ∀ g i, ρ g (e (X i)) = e (homogeneousComponent 1 (ρ g (X i))) := by
  let := Fintype.ofFinite Γ
  let y : σ → MvPolynomial σ k := fun i => projection ρ (X i)
  have ht : Tangent w y := fun i => ⟨h.projection_weight (isWeightedHomogeneous_X k w i),
    (h.linear_projection hw hu _).trans (homogeneousComponent_eq_self (isHomogeneous_X k i))⟩
  let e := AlgEquiv.ofBijective _ (ht.bijective hw)
  have he (i : σ) : e (X i) = projection ρ (X i) := aeval_X y i
  refine ⟨e, ?_, fun g i => ?_⟩
  · simp_rw [he]
    exact ht
  · rw [he, ← projection_equivariant]
    exact ((projection_linear ρ (ρ g (X i))).trans (h.projection_of_linear hw _)).symm

end Langlands.Endoscopy.Weighted.GradedSubstitution
