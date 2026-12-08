import Langlands.Representation.NormalizedIntertwining.Archimedean.InversionHaarScaling

/-!
# Inducing characters and the inversion Jacobian

The target inducing character is the Weyl transport of the source character
multiplied by the inverse-conjugation pushforward factor on the inversion radical.
-/

noncomputable section

open scoped BigOperators NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

private theorem prod_upperPair {r : ℕ} {M : Type*} [CommMonoid M] (f : Fin r → Fin r → M) :
    (∏ ij : {ij : Fin r × Fin r // ij.1 < ij.2}, f ij.val.1 ij.val.2) =
      ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j => i < j), f i j := by
  let e : (Σ i : Fin r, {j : Fin r // i < j}) ≃ {ij : Fin r × Fin r // ij.1 < ij.2} :=
    { toFun := fun ⟨i, j, h⟩ => ⟨(i, j), h⟩
      invFun := fun ⟨⟨i, j⟩, h⟩ => ⟨i, j, h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.prod_equiv e (fun x => f x.1 x.2.val) _ (fun _ => rfl), Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (Finset.prod_subtype (Finset.univ.filter (fun j => i < j)) (by simp) (f i)).symm

private def orderPair {r : ℕ} (e : Equiv.Perm (Fin r))
    (ij : {ij : Fin r × Fin r // ij.1 < ij.2}) : {ij : Fin r × Fin r // ij.1 < ij.2} :=
  ⟨(min (e ij.val.1) (e ij.val.2), max (e ij.val.1) (e ij.val.2)),
    min_lt_max.mpr (e.injective.ne ij.property.ne)⟩

private theorem orderPair_inverse {r : ℕ} (e : Equiv.Perm (Fin r))
    (ij : {ij : Fin r × Fin r // ij.1 < ij.2}) : orderPair e.symm (orderPair e ij) = ij := by
  apply Subtype.ext
  change (min (e.symm (min (e ij.val.1) (e ij.val.2))) (e.symm (max (e ij.val.1) (e ij.val.2))),
    max (e.symm (min (e ij.val.1) (e ij.val.2))) (e.symm (max (e ij.val.1) (e ij.val.2)))) = ij.val
  rcases le_total (e ij.val.1) (e ij.val.2) with h | h
  · simp [min_eq_left h, max_eq_right h, min_eq_left ij.property.le, max_eq_right ij.property.le]
  · simp [min_eq_right h, max_eq_left h, min_eq_right ij.property.le, max_eq_left ij.property.le]

private def orderPairEquiv {r : ℕ} (e : Equiv.Perm (Fin r)) :
    {ij : Fin r × Fin r // ij.1 < ij.2} ≃ {ij : Fin r × Fin r // ij.1 < ij.2} where
  toFun := orderPair e
  invFun := orderPair e.symm
  left_inv := orderPair_inverse e
  right_inv := fun ij => by simpa only [Equiv.symm_symm] using orderPair_inverse e.symm ij

variable {F : Type} [RCLike F] {N : ℕ} (B : BlockShape N)

private def leviAbs (m : B.Levi F) (i : Fin B.length) : ℝ :=
  ((normalizedDeterminantAbs F _ (m i) : ℝ≥0) : ℝ)

private theorem leviAbs_pos (m : B.Levi F) (i : Fin B.length) : 0 < leviAbs B m i :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))

private def pairFactor (m : B.Levi F) (i j : Fin B.length) : ℝ :=
  leviAbs B m i ^ B.size j / leviAbs B m j ^ B.size i

private theorem pairFactor_pos (m : B.Levi F) (i j : Fin B.length) :
    0 < pairFactor B m i j :=
  div_pos (pow_pos (leviAbs_pos B m i) _) (pow_pos (leviAbs_pos B m j) _)

private def pairwiseModulus (m : B.Levi F) : ℝ :=
  ∏ ij : B.UpperPair, pairFactor B m ij.val.1 ij.val.2

private theorem pairwiseModulus_nonneg (m : B.Levi F) : 0 ≤ pairwiseModulus B m :=
  Finset.prod_nonneg fun ij _ => (pairFactor_pos B m ij.val.1 ij.val.2).le

private theorem inducingCharacter_eq_sqrt_mul (s : Fin B.length → ℂ) (m : B.Levi F) :
    inducingCharacter B s m =
      (Real.sqrt (pairwiseModulus B m) : ℂ) * ∏ i, (leviAbs B m i : ℂ) ^ s i := by
  rw [pairwiseModulus, prod_upperPair (pairFactor B m)]
  change _ = (Real.sqrt (∏ i : Fin B.length, ∏ j ∈ Finset.univ.filter (fun j => i < j),
    leviAbs B m i ^ B.size j / leviAbs B m j ^ B.size i) : ℂ) * _
  rw [sqrt_pairwiseBlockModulus _ _ (leviAbs_pos B m), Complex.ofReal_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  change (leviAbs B m i : ℂ) ^ (s i + (blockHalfExponent B.size i : ℂ)) = _
  rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (leviAbs_pos B m i).ne'),
    Complex.ofReal_cpow (leviAbs_pos B m i).le, mul_comm]

variable (σ : Equiv.Perm (Fin B.length))

private theorem pairwiseModulus_permuted (m : B.Levi F) :
    let m' : (permutedShape B σ).Levi F := fun i => m (σ⁻¹ i)
    pairwiseModulus B m * (inversionConjugationFactor B σ m' : ℝ) ^ 2 =
      pairwiseModulus (permutedShape B σ) m' := by
  let A := permutedShape B σ
  let m' : A.Levi F := fun i => m (σ⁻¹ i)
  let P (ij : A.UpperPair) : Prop := σ⁻¹ ij.val.2 < σ⁻¹ ij.val.1
  let f (ij : A.UpperPair) := pairFactor A m' ij.val.1 ij.val.2
  let d (ij : A.UpperPair) := if P ij then (f ij)⁻¹ else f ij
  have hsource : (∏ ij : A.UpperPair, d ij) = pairwiseModulus B m := by
    change (∏ ij : A.UpperPair, d ij) = ∏ ij : B.UpperPair, pairFactor B m ij.val.1 ij.val.2
    let e : A.UpperPair ≃ B.UpperPair := orderPairEquiv σ.symm
    refine Fintype.prod_equiv e d _ fun ij => ?_
    change (if P ij then (f ij)⁻¹ else f ij) = pairFactor B m
      (min (σ⁻¹ ij.val.1) (σ⁻¹ ij.val.2)) (max (σ⁻¹ ij.val.1) (σ⁻¹ ij.val.2))
    have hf : f ij = pairFactor B m (σ⁻¹ ij.val.1) (σ⁻¹ ij.val.2) := rfl
    rw [hf]
    by_cases h : P ij
    · have h' : σ⁻¹ ij.val.2 ≤ σ⁻¹ ij.val.1 := h.le
      rw [ite_eq_left h, min_eq_right h', max_eq_left h']
      exact inv_div _ _
    · have h' : σ⁻¹ ij.val.1 ≤ σ⁻¹ ij.val.2 := le_of_not_gt h
      rw [ite_eq_right h, min_eq_left h', max_eq_right h']
  have hfactor : (inversionConjugationFactor B σ m' : ℝ) =
      ∏ ij : A.UpperPair, if P ij then f ij else 1 := by
    unfold inversionConjugationFactor
    push_cast
    rw [← Finset.prod_filter]
    exact (Finset.prod_subtype (Finset.univ.filter P) (by simp [P]) f).symm
  change pairwiseModulus B m * (inversionConjugationFactor B σ m' : ℝ) ^ 2 =
    ∏ ij : A.UpperPair, f ij
  rw [← hsource, hfactor, pow_two, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ij _ => ?_
  by_cases h : P ij
  · have hf : f ij ≠ 0 := (pairFactor_pos A m' ij.val.1 ij.val.2).ne'
    simp [d, h, hf]
  · simp [d, h]

/-- Inverse Levi conjugation on the inversion radical supplies the change in the half modulus
from the source to the target inducing character. -/
theorem inducingCharacter_permuted_eq (s : Fin B.length → ℂ) (m : B.Levi F) :
    let m' : (permutedShape B σ).Levi F := fun i => m (σ⁻¹ i)
    inducingCharacter (permutedShape B σ) (permutedParameter σ s) m' =
      (((inversionConjugationFactor B σ m' : ℝ≥0) : ℝ) : ℂ) * inducingCharacter B s m := by
  let A := permutedShape B σ
  let m' : A.Levi F := fun i => m (σ⁻¹ i)
  have hprod :
      (∏ i : Fin A.length, (leviAbs A m' i : ℂ) ^ (permutedParameter σ s) i) =
        ∏ i : Fin B.length, (leviAbs B m i : ℂ) ^ s i :=
    Fintype.prod_equiv σ.symm _ _ fun _ => rfl
  have hsqrt : Real.sqrt (pairwiseModulus A m') =
      Real.sqrt (pairwiseModulus B m) * (inversionConjugationFactor B σ m' : ℝ) := by
    rw [← pairwiseModulus_permuted B σ m, Real.sqrt_mul (pairwiseModulus_nonneg B m),
      Real.sqrt_sq (NNReal.coe_nonneg _)]
  change inducingCharacter A (permutedParameter σ s) m' = _
  rw [inducingCharacter_eq_sqrt_mul, inducingCharacter_eq_sqrt_mul, hprod, hsqrt,
    Complex.ofReal_mul]
  ring

end Langlands.NormalizedIntertwining.Archimedean
