import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalStages
import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalParameterCompatibility
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexLeviAssembly
import Langlands.Representation.Archimedean.ComplexJacquetBorel

/-! # Imaginary twists of complex classical inducing data

On a block of the diagonal Levi, a common imaginary shift corresponds to the
normalized determinant character. The residual tuple stays fixed for such shifts.
The diagonal formulas also apply to independent shifts on the torus. -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC SplitBC.LeviBlocks ClassicalForm Langlands.Weil.Archimedean
open Langlands.Archimedean (characterOfParams)
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)

variable {n m : ℕ}

/-- The unitary unramified character `|·|_ℂ ^ (it)`. -/
def imaginaryData (t : ℝ) : ComplexCharacterData := characterOfParams 0 (t * Complex.I)

theorem imaginaryData_apply (t : ℝ) (z : ComplexWeil) :
    ((imaginaryData t).character z : ℂ) = (((complexNorm z : ℝˣ) : ℝ) : ℂ) ^
      ((t : ℂ) * Complex.I) := by
  rw [character_eq_complexNorm]
  change _ ^ (0 : ℤ) * _ = _
  rw [zpow_zero, one_mul]
  rfl

theorem imaginaryData_zero : (imaginaryData 0).character = 1 := by
  ext z
  rw [imaginaryData_apply]
  simp

theorem isUnitary_imaginaryData (t : Fin n → ℝ) :
    IsUnitary (dataCharacter fun i => imaginaryData (t i)) := by
  intro i z
  apply norm_character_of_exponent_re_zero (d := imaginaryData (t i)) _ z
  change ((t i : ℂ) * Complex.I).re = 0
  simp

/-- Twist each inducing character by the indicated imaginary power. -/
def imaginaryTwist (d : Fin n → ComplexCharacterData) (t : Fin n → ℝ) : Fin n → ComplexCharacterData :=
  fun i => (d i).mul (imaginaryData (t i))

theorem imaginaryTwist_weight (d : Fin n → ComplexCharacterData) (t : Fin n → ℝ) (i : Fin n) :
    (imaginaryTwist d t i).weight = (d i).weight := by
  change (d i).weight + 0 = _
  rw [add_zero]

theorem imaginaryTwist_exponent (d : Fin n → ComplexCharacterData) (t : Fin n → ℝ) (i : Fin n) :
    (imaginaryTwist d t i).exponent = (d i).exponent + (t i : ℂ) * Complex.I := rfl

theorem dataCharacter_imaginaryTwist (d : Fin n → ComplexCharacterData) (t : Fin n → ℝ) :
    dataCharacter (imaginaryTwist d t) =
      dataCharacter d * dataCharacter (fun i => imaginaryData (t i)) := rfl

theorem IsUnitary.imaginaryTwist {d : Fin n → ComplexCharacterData} (hd : IsUnitary (dataCharacter d))
    (t : Fin n → ℝ) : IsUnitary (dataCharacter (ComplexClassical.imaginaryTwist d t)) :=
  hd.mul (isUnitary_imaginaryData t)

section Blocks

variable (c : EvenOrthogonal.Cuts n) (t : c.ends → ℝ)

/-- Give each general linear block its own shift and the residual factor zero shift. -/
def blockTimes (x : Fin n) : ℝ :=
  if hx : (x : ℕ) < c.last then t (cellOf c x hx).1 else 0

theorem blockTimes_blockCoord (k : c.ends) (i : Fin (c.width k)) :
    blockTimes c t (blockCoord c k i) = t k := by
  have hx : ((blockCoord c k i : Fin n) : ℕ) < c.last := blockPos_lt_last (b := .sp) c k i
  rw [blockTimes, dite_eq_left hx, cellOf_blockCoord]

theorem residualCharacter_imaginaryTwist (d : Fin n → ComplexCharacterData) :
    residualCharacter c (dataCharacter (imaginaryTwist d (blockTimes c t))) =
      residualCharacter c (dataCharacter d) := by
  funext i
  have hx : ¬ ((residualCoord c i : Fin n) : ℕ) < c.last := Nat.not_lt.mpr (Nat.le_add_right _ _)
  change (d (residualCoord c i)).character * (imaginaryData (blockTimes c t (residualCoord c i))).character = _
  rw [blockTimes, dite_eq_right hx, imaginaryData_zero]
  ext z
  simp [residualCharacter, dataCharacter]

theorem blockCharacter_imaginaryTwist (d : Fin n → ComplexCharacterData) (k : c.ends) :
    blockCharacter c (dataCharacter (imaginaryTwist d (blockTimes c t))) k =
      blockCharacter c (dataCharacter d) k * (fun _ => (imaginaryData (t k)).character) := by
  funext i
  change (d (blockCoord c k i)).character * (imaginaryData (blockTimes c t (blockCoord c k i))).character = _
  rw [blockTimes_blockCoord]
  rfl

/-- On the diagonal torus of each general linear block the extra character factors through
its determinant, the product of its diagonal entries. -/
theorem block_torusProduct_imaginaryTwist (d : Fin n → ComplexCharacterData) (k : c.ends)
    (x : Fin (c.width k) → ℂˣ) :
    torusProduct (blockCharacter c (dataCharacter (imaginaryTwist d (blockTimes c t))) k) id x =
      torusProduct (blockCharacter c (dataCharacter d) k) id x *
        (imaginaryData (t k)).character (∏ i, x i) := by
  rw [blockCharacter_imaginaryTwist, map_prod]
  simp only [torusProduct, MonoidHom.coe_mk, OneHom.coe_mk, Pi.mul_apply,
    ContinuousMonoidHom.mul_apply, id_eq, Finset.prod_mul_distrib]

/-- On the Weil side each standard block is multiplied by the same scalar throughout. -/
theorem glParameter_imaginaryTwist (d : Fin n → ComplexCharacterData) (k : c.ends)
    (z : ComplexWeil) :
    (glParameter (blockCharacter c (dataCharacter (imaginaryTwist d (blockTimes c t))) k) z :
        Matrix (Fin (c.width k)) (Fin (c.width k)) ℂ) =
      ((((complexNorm z : ℝˣ) : ℝ) : ℂ) ^ ((t k : ℂ) * Complex.I)) •
        (glParameter (blockCharacter c (dataCharacter d) k) z :
          Matrix (Fin (c.width k)) (Fin (c.width k)) ℂ) := by
  rw [blockCharacter_imaginaryTwist, coe_glParameter, coe_glParameter]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, Pi.mul_apply,
      ContinuousMonoidHom.mul_apply, Units.val_mul, imaginaryData_apply, smul_eq_mul]
    rw [mul_comm]
  · simp [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij]

end Blocks

section BC

variable (b : Family) (d : Fin n → ComplexCharacterData) (t : Fin n → ℝ)

theorem bcExponent_imaginaryTwist :
    bcExponent b (imaginaryTwist d t) = bcExponent b d +
      bcExponent b (fun i => imaginaryData (t i)) := by
  unfold Langlands.RealReductive.ParabolicPair.ComplexDual
  apply LinearMap.ext
  intro H
  simp only [bcExponent, exponentDual_apply, imaginaryTwist_exponent,
    mul_add, add_mul, Finset.sum_add_distrib]
  rfl

theorem dualParameter_imaginaryTwist (z : ComplexWeil) :
    dualParameter b (dataCharacter (imaginaryTwist d t)) z =
      dualParameter b (dataCharacter d) z * dualParameter b (dataCharacter fun i => imaginaryData (t i)) z :=
  bcParameter_mul _ _ _ _

theorem isBCParameter_imaginaryTwist (c : EvenOrthogonal.Cuts n) (hd : IsUnitary (dataCharacter d)) :
    IsBCParameter b (bcCutInduction b c (imaginaryTwist d t))
      (dualParameter b (dataCharacter d * dataCharacter (fun i => imaginaryData (t i)))) :=
  IsBCParameter.of_isUnitaryEquivalent (bcCutInduction_equivalent b c _)
    (isBCParameter_mulData b hd (isUnitary_imaginaryData t))

end BC

section Even

variable (m : ℕ) (d : Fin (m + 1) → ComplexCharacterData) (t : Fin (m + 1) → ℝ)

theorem evenExponent_imaginaryTwist :
    evenExponent m (imaginaryTwist d t) = evenExponent m d +
      evenExponent m (fun i => imaginaryData (t i)) := by
  unfold Langlands.RealReductive.ParabolicPair.ComplexDual
  apply LinearMap.ext
  intro H
  simp only [evenExponent, exponentDual_apply, imaginaryTwist_exponent,
    mul_add, add_mul, Finset.sum_add_distrib]
  rfl

theorem evenParameter_imaginaryTwist (z : ComplexWeil) :
    evenParameter m (dataCharacter (imaginaryTwist d t)) z =
      evenParameter m (dataCharacter d) z * evenParameter m (dataCharacter fun i => imaginaryData (t i)) z :=
  evenParameter_mul _ _ _ _

theorem isEvenParameter_imaginaryTwist (c : EvenOrthogonal.Cuts (m + 1))
    (hd : IsUnitary (dataCharacter d)) :
    IsEvenParameter m (evenCutInduction c (imaginaryTwist d t))
      (evenParameter m (dataCharacter d * dataCharacter (fun i => imaginaryData (t i)))) :=
  IsEvenParameter.of_isUnitaryEquivalent (evenCutInduction_equivalent c _)
    (isEvenParameter_mulData m hd (isUnitary_imaginaryData t))

end Even

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
