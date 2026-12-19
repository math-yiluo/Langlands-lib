import Langlands.Endoscopy.Tempered.ClassicalWeilStatement

/-! # Explicit cancellation for classical groups in AGIKMS D.5 -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis LocalClassField Theta

namespace CartanLines
variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)

/-- The Steinberg relation removes the factor of two in a middle line. -/
theorem half_symbol (a : Fˣ) : hilbertSymbol F (half a) (-1) = hilbertSymbol F a (-1) := by
  let t := Units.mk0 (2 : F) two_ne_zero
  have ht : (t : F) ≠ 1 := by change (2 : F) ≠ 1; norm_num
  have h := hilbertSymbol_one_sub t ht
  have h' : Units.mk0 (1 - (t : F)) (sub_ne_zero.2 (Ne.symm ht)) = -1 := by
    ext
    change (1 : F) - 2 = -1
    ring
  rw [h'] at h
  change hilbertSymbol F (a / t) (-1) = _
  rw [div_eq_mul_inv, hilbertSymbol_mul_left, hilbertSymbol_inv_left, h, mul_one]

theorem epsilonValue_sq (a : Fˣ) :
    epsilonValue ψ a ^ 2 = ((hilbertSymbol F a (-1) : ℤ) : ℂ) := by
  have hh : epsilonValue ψ a = (normalizedWeilIndex a ψ)⁻¹ := by
    rw [normalizedWeilIndex, inv_div, epsilonValue]
  rw [hh, inv_pow, normalizedWeilIndex_sq]
  rcases Int.units_eq_one_or (hilbertSymbol F a (-1)) with h | h <;> simp [h]

private def twist (a : Fˣ) : ℂ := weilIndexOne (ψ.scale (half a)) / weilIndexOne (ψ.scale a)

private theorem twist_sq (a : Fˣ) : twist ψ a ^ 2 = 1 := by
  have h : normalizedWeilIndex (half a) ψ ^ 2 = normalizedWeilIndex a ψ ^ 2 := by
    rw [normalizedWeilIndex_sq, normalizedWeilIndex_sq, half_symbol]
  have hw := weilIndexOne_ne_zero ψ
  have ha := weilIndexOne_ne_zero (ψ.scale a)
  rw [normalizedWeilIndex, normalizedWeilIndex, div_pow, div_pow] at h
  rw [twist, div_pow, div_eq_iff (pow_ne_zero 2 ha), one_mul]
  exact (div_left_inj' (pow_ne_zero 2 hw)).mp h

private theorem product_formula (C : CartanLines F) :
    gammaProduct ψ C * epsilonProduct ψ C =
      weilIndexOne ψ ^ (C.trivial + C.quadratic + C.middle) * twist ψ C.a ^ C.middle := by
  unfold gammaProduct epsilonProduct epsilonValue twist
  rw [pow_add, pow_add, pow_add, div_pow, div_pow, div_pow]
  have ha := weilIndexOne_ne_zero (ψ.scale C.a)
  field_simp

private theorem unitary_formula (n : ℕ) (a : Fˣ) :
    gammaProduct ψ (unitary n a) * epsilonProduct ψ (unitary n a) =
      weilIndexOne ψ ^ n * twist ψ a ^ n := by
  rw [product_formula]
  change weilIndexOne ψ ^ (n / 2 + n / 2 + n % 2) * twist ψ a ^ (n % 2) = _
  rw [show n / 2 + n / 2 + n % 2 = n by omega]
  congr 1
  calc
    _ = twist ψ a ^ (n % 2 + 2 * (n / 2)) := by rw [pow_add, pow_mul, twist_sq, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem multiplicative (C C₁ C₂ : CartanLines F) (h : Endoscopic C C₁ C₂) :
    gammaProduct ψ C * epsilonProduct ψ C =
      (gammaProduct ψ C₁ * epsilonProduct ψ C₁) * (gammaProduct ψ C₂ * epsilonProduct ψ C₂) := by
  cases h
  case unitaryPair =>
    rw [unitary_formula, unitary_formula, unitary_formula, pow_add, pow_add]
    ring
  all_goals simp only [product_formula, split, evenSO, Nat.add_zero, pow_zero, mul_one, pow_add,
    pow_one]
  all_goals ring

theorem gammaProduct_ne (C : CartanLines F) : gammaProduct ψ C ≠ 0 := by
  unfold gammaProduct
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (weilIndexOne_ne_zero _))
    (pow_ne_zero _ (weilIndexOne_ne_zero _))) (pow_ne_zero _ (weilIndexOne_ne_zero _))

theorem epsilonProduct_ne (C : CartanLines F) : epsilonProduct ψ C ≠ 0 := by
  exact pow_ne_zero _ (div_ne_zero (weilIndexOne_ne_zero ψ) (weilIndexOne_ne_zero (ψ.scale C.a)))

theorem weights_product (C : CartanLines F) (h : ℕ) :
    (∏ i, weilIndexOne (ψ.scale (C.weights h i))) = gammaProduct ψ C := by
  simp only [Fintype.prod_sum_type, weights, Sum.elim_inl, Sum.elim_inr,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, weilIndexOne_scale_neg,
    UnitaryAdditiveCharacter.scale_one, inv_pow, gammaProduct]
  rw [mul_inv_cancel₀ (pow_ne_zero h (weilIndexOne_ne_zero ψ)), mul_one, mul_assoc]

theorem diagonal_index {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → Fˣ)
    {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [TopologicalSpace V] [IsModuleTopology F V]
    (β : LinearMap.BilinForm F V) (e : V ≃ₜ+ (ι → F))
    (he : ∀ x, β x x / 2 = ∑ i, (a i : F) * e x i ^ 2) :
    weilIndex (halfDiagonal ψ β) = ∏ i, weilIndexOne (ψ.scale (a i)) := by
  have := IsModuleTopology.isTopologicalAddGroup F V
  have := locallyCompactSpace_of_finiteDimensional F V
  have := secondCountableTopology_of_finiteDimensional F V
  have := compactOpenExhaustion_of_finiteDimensional F V
  have := t2Space_of_finiteDimensional F V
  have := compactOpenExhaustion_of_finiteDimensional F (ι → F)
  have := locallyCompactSpace_of_finiteDimensional F (ι → F)
  have := secondCountableTopology_of_finiteDimensional F (ι → F)
  rw [← weilIndex_diagonal, ← weilIndex_comp_addEquiv (isCharacterOfSecondDegree_diagonal ψ a) e]
  congr 1
  funext x
  rw [halfDiagonal, he]

end CartanLines
open CartanLines

theorem classicalWeil : ClassicalWeilStatement := by
  classical
  intro F _ _ _ _ _ ψ
  refine ⟨fun a => ⟨epsilonValue_sq ψ a, ?_⟩, ?_⟩
  · rw [epsilonValue_sq, epsilonValue_sq, half_symbol]
  intro C C₁ C₂ h h₀ h₁ h₂ V V' _ _ _ _ _ _ _ _ _ _ β β' e e' he he'
  have hG := diagonal_index ψ (C.weights h₀) β e he
  rw [weights_product] at hG
  have hH := diagonal_index ψ (Sum.elim (C₁.weights h₁) (C₂.weights h₂)) β' e' he'
  rw [Fintype.prod_sum_type] at hH
  simp only [Sum.elim_inl, Sum.elim_inr, weights_product] at hH
  refine ⟨hG, hH, ?_⟩
  rw [fourierTransferFactor, hG, hH, div_mul_div_comm, multiplicative ψ C C₁ C₂ h,
    mul_mul_mul_comm, div_self]
  exact mul_ne_zero (mul_ne_zero (gammaProduct_ne _ _) (gammaProduct_ne _ _))
    (mul_ne_zero (epsilonProduct_ne _ _) (epsilonProduct_ne _ _))

end Langlands.Endoscopy.Tempered
