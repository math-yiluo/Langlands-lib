import Langlands.Group.GL.BlockModulusHaarProof
import Langlands.Representation.NormalizedIntertwining.WeylIwasawa

/-! # The block modulus factors for Weyl exchange -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear
open scoped BigOperators NNReal

universe uF

variable {p n : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (T : F.TopologicalData) (B : BlockShape n) (σ : Equiv.Perm (Fin B.length))

/-- The determinant ratio for an ordered pair of blocks. -/
def orderedBlockModulus (m : B.Levi F.Carrier) (i j : Fin B.length) : ℝ≥0ˣ :=
  T.determinantNorm (B.size i) (m i) ^ B.size j /
    T.determinantNorm (B.size j) (m j) ^ B.size i

/-- The product of block modulus factors on the forward inversion coordinates. -/
def forwardInversionModulus (m : B.Levi F.Carrier) : ℝ≥0ˣ :=
  ∏ ij : InvertedPair B σ,
    orderedBlockModulus T (permutedShape B σ) (permutedLeviEquiv B σ m) ij.val.val.1 ij.val.val.2

private theorem leviModulus_eq_prod_orderedBlockModulus (m : B.Levi F.Carrier) :
    T.leviModulus B m = ∏ ij : B.UpperPair, orderedBlockModulus T B m ij.val.1 ij.val.2 := by
  apply Units.ext
  rw [T.leviModulus_eq_upperPair_prod B]
  simp only [Units.coe_prod, orderedBlockModulus, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]

private def reorderUpperPair {r : ℕ} (e : Equiv.Perm (Fin r))
    (ij : {ij : Fin r × Fin r // ij.1 < ij.2}) : {ij : Fin r × Fin r // ij.1 < ij.2} :=
  ⟨(min (e ij.val.1) (e ij.val.2), max (e ij.val.1) (e ij.val.2)),
    min_lt_max.mpr (e.injective.ne ij.property.ne)⟩

private theorem reorderUpperPair_symm {r : ℕ} (e : Equiv.Perm (Fin r))
    (ij : {ij : Fin r × Fin r // ij.1 < ij.2}) :
    reorderUpperPair e.symm (reorderUpperPair e ij) = ij := by
  apply Subtype.ext
  change (min (e.symm (min (e ij.val.1) (e ij.val.2))) (e.symm (max (e ij.val.1) (e ij.val.2))),
    max (e.symm (min (e ij.val.1) (e ij.val.2))) (e.symm (max (e ij.val.1) (e ij.val.2)))) = ij.val
  rcases le_total (e ij.val.1) (e ij.val.2) with h | h
  · simp [min_eq_left h, max_eq_right h, min_eq_left ij.property.le, max_eq_right ij.property.le]
  · simp [min_eq_right h, max_eq_left h, min_eq_right ij.property.le, max_eq_left ij.property.le]

private def reorderUpperPairEquiv {r : ℕ} (e : Equiv.Perm (Fin r)) :
    {ij : Fin r × Fin r // ij.1 < ij.2} ≃ {ij : Fin r × Fin r // ij.1 < ij.2} where
  toFun := reorderUpperPair e
  invFun := reorderUpperPair e.symm
  left_inv := reorderUpperPair_symm e
  right_inv ij := by simpa only [Equiv.symm_symm] using reorderUpperPair_symm e.symm ij

/-- An inverted block pair contributes reciprocal factors before and after the permutation. -/
theorem leviModulus_mul_forwardInversionModulus_sq (m : B.Levi F.Carrier) :
    T.leviModulus B m * forwardInversionModulus T B σ m ^ 2 =
      T.leviModulus (permutedShape B σ) (permutedLeviEquiv B σ m) := by
  let A := permutedShape B σ
  let σA : Equiv.Perm (Fin A.length) := σ
  let P (ij : A.UpperPair) : Prop := σA⁻¹ ij.val.2 < σA⁻¹ ij.val.1
  let f (ij : A.UpperPair) := orderedBlockModulus T A (permutedLeviEquiv B σ m) ij.val.1 ij.val.2
  let g (ij : B.UpperPair) := orderedBlockModulus T B m ij.val.1 ij.val.2
  let d (ij : A.UpperPair) := if P ij then (f ij)⁻¹ else f ij
  have hfg (ij : A.UpperPair) :
      f ij = orderedBlockModulus T B m (σ.symm ij.val.1) (σ.symm ij.val.2) := rfl
  have hg : (∏ ij : A.UpperPair, d ij) = ∏ ij : B.UpperPair, g ij := by
    let e : A.UpperPair ≃ B.UpperPair := reorderUpperPairEquiv σ.symm
    refine Fintype.prod_equiv e d g fun ij => ?_
    change (if P ij then (f ij)⁻¹ else f ij) = orderedBlockModulus T B m
      (min (σ.symm ij.val.1) (σ.symm ij.val.2)) (max (σ.symm ij.val.1) (σ.symm ij.val.2))
    rw [hfg]
    by_cases h : P ij
    · have h' : σ.symm ij.val.2 ≤ σ.symm ij.val.1 := h.le
      rw [ite_eq_left h, min_eq_right h', max_eq_left h']
      exact inv_div _ _
    · have h' : σ.symm ij.val.1 ≤ σ.symm ij.val.2 := le_of_not_gt h
      rw [ite_eq_right h, min_eq_left h', max_eq_right h']
  have hf : forwardInversionModulus T B σ m = ∏ ij : A.UpperPair, if P ij then f ij else 1 := by
    change (∏ ij : Subtype P, f ij.val) = _
    rw [← Finset.prod_filter]
    exact (Finset.prod_subtype (Finset.univ.filter P) (by simp [P]) f).symm
  rw [leviModulus_eq_prod_orderedBlockModulus T B, leviModulus_eq_prod_orderedBlockModulus T A]
  change (∏ ij : B.UpperPair, g ij) * forwardInversionModulus T B σ m ^ 2 = ∏ ij : A.UpperPair, f ij
  rw [← hg, hf, pow_two, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro ij _
  by_cases h : P ij
  · simp only [d, ite_eq_left h, inv_mul_cancel_left]
  · simp only [d, ite_eq_right h, mul_one]

/-- The product of the square roots of the two Levi moduli times the inversion
modulus equals the target Levi modulus. -/
theorem halfModuli_mul_forwardInversionModulus (m : B.Levi F.Carrier) :
    (NNReal.sqrt (T.leviModulus B m : ℝ≥0) *
      NNReal.sqrt (T.leviModulus (permutedShape B σ) (permutedLeviEquiv B σ m) : ℝ≥0)) *
        (forwardInversionModulus T B σ m : ℝ≥0) =
      (T.leviModulus (permutedShape B σ) (permutedLeviEquiv B σ m) : ℝ≥0) := by
  have h := congrArg (fun x : ℝ≥0ˣ => (x : ℝ≥0))
    (leviModulus_mul_forwardInversionModulus_sq T B σ m)
  simp only [Units.val_mul, Units.val_pow_eq_pow_val] at h
  let a := (T.leviModulus B m : ℝ≥0)
  let b := (T.leviModulus (permutedShape B σ) (permutedLeviEquiv B σ m) : ℝ≥0)
  let c := (forwardInversionModulus T B σ m : ℝ≥0)
  change NNReal.sqrt a * NNReal.sqrt b * c = b
  calc
    _ = NNReal.sqrt (a * c ^ 2) * NNReal.sqrt b := by
      rw [NNReal.sqrt_mul, NNReal.sqrt_sq]
      ac_rfl
    _ = b := by
      change a * c ^ 2 = b at h
      rw [h, NNReal.mul_self_sqrt]

end Langlands.NormalizedIntertwining
