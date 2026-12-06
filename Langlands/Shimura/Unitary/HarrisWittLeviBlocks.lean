import Langlands.Algebra.CentralLieProjection
import Langlands.Algebra.FiniteDimensionalLieQuotient
import Langlands.Representation.Archimedean.RankOneMatrixCoefficient
import Langlands.Shimura.Unitary.HarrisMiddleCompact

/-! # The commuting factors of the Harris Witt Levi -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Shimura

open Langlands.Algebra Langlands.Algebra.RankOneMatrix
open Langlands.Algebra.LieCasimir (ι_mem_center_of_lie_eq_zero)
open Langlands.Archimedean (IsIrreducibleLieRepresentation)
open Langlands.Archimedean.RankOneMatrixCoefficient
open UniversalEnvelopingAlgebra
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [DecidableEq I] (d : I) (r : ℕ)

local notation "D" => Fin (r + 2)
local notation "a" => (0 : D)
local notation "b" => Fin.last (r + 1)
local notation "Mat" => Matrix D D ℂ
local notation "𝔤" => HarrisLieAlgebra (r + 2) I
local notation "𝔩" => harrisWittLevi d r
local notation "𝔪" => Matrix (Fin r) (Fin r) ℂ
local notation "e" => wittConjugation (harrisWitt_indices_ne r)

private theorem outside_mem_harrisWittLevi (X : 𝔤) :
    HarrisLieAlgebra.mk X.factor (fun i => if i = d then 0 else X.matrices i) ∈ 𝔩 := by
  rw [mem_harrisWittLevi]
  intro i j _
  change (e).symm (if d = d then (0 : Mat) else X.matrices d) i j = 0
  simp

/-- Drop the distinguished matrix coordinate, retaining the similitude
and all other matrix places. -/
def harrisOutsideLevi : 𝔤 →ₗ⁅ℂ⁆ (𝔩) where
  toFun X := ⟨HarrisLieAlgebra.mk X.factor (fun i => if i = d then 0 else X.matrices i),
    outside_mem_harrisWittLevi d r X⟩
  map_add' X Y := by
    apply Subtype.ext
    apply HarrisLieAlgebra.ext
    · rfl
    · funext i
      change (if i = d then 0 else X.matrices i + Y.matrices i) =
        (if i = d then 0 else X.matrices i) + (if i = d then 0 else Y.matrices i)
      by_cases hi : i = d <;> simp [hi]
  map_smul' c X := by
    apply Subtype.ext
    apply HarrisLieAlgebra.ext
    · rfl
    · funext i
      change (if i = d then 0 else c • X.matrices i) = c • (if i = d then 0 else X.matrices i)
      by_cases hi : i = d <;> simp [hi]
  map_lie' {X Y} := by
    apply Subtype.ext
    apply HarrisLieAlgebra.ext
    · rfl
    · funext i
      let Z := HarrisLieAlgebra.mk X.factor (fun i => if i = d then 0 else X.matrices i)
      let W := HarrisLieAlgebra.mk Y.factor (fun i => if i = d then 0 else Y.matrices i)
      change (if i = d then 0 else ⁅X, Y⁆.matrices i) = ⁅Z, W⁆.matrices i
      simp only [HarrisLieAlgebra.matrices_lie, Pi.sub_apply, Pi.mul_apply, Z, W, HarrisLieAlgebra.matrices_mk]
      by_cases hi : i = d <;> simp [hi]

@[simp] theorem harrisOutsideLevi_factor (X : 𝔤) :
    ((harrisOutsideLevi d r X : 𝔩) : 𝔤).factor = X.factor := rfl

@[simp] theorem harrisOutsideLevi_matrices (X : 𝔤) (i : I) :
    ((harrisOutsideLevi d r X : 𝔩) : 𝔤).matrices i = if i = d then 0 else X.matrices i := rfl

@[simp] theorem harrisOutsideLevi_wittLie (X : Mat) :
    harrisOutsideLevi d r (harrisWittLie d r X) = 0 := by
  apply Subtype.ext
  apply HarrisLieAlgebra.ext
  · rfl
  · funext i
    change (↑(harrisOutsideLevi d r (harrisWittLie d r X)) : 𝔤).matrices i = 0
    by_cases hi : i = d <;> simp [hi, Pi.single_eq_of_ne]

@[simp] theorem harrisOutsideLevi_positiveCompactLie (X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    harrisOutsideLevi d r (harrisPositiveCompactLie d r X) = 0 := by
  apply Subtype.ext
  apply HarrisLieAlgebra.ext
  · rfl
  · funext i
    change (↑(harrisOutsideLevi d r (harrisPositiveCompactLie d r X)) : 𝔤).matrices i = 0
    by_cases hi : i = d <;> simp [hi, harrisPositiveCompactLie_matrices, Pi.single_eq_of_ne]

private theorem harrisMiddleLie_eq_wittLie (X : 𝔪) :
    (harrisMiddleLie d r X : 𝔤) = harrisWittLie d r (harrisMiddleBlock r X 0) := by
  apply HarrisLieAlgebra.ext
  · rfl
  · change Pi.single (M := fun _ : I => Mat) d (harrisMiddleBlock r X 0) =
      Pi.single d ((e) (harrisMiddleBlock r X 0))
    rw [wittConjugation_harrisMiddleBlock]

theorem outside_lie_middle_eq_zero (X : 𝔤) (Y : 𝔪) :
    ⁅harrisOutsideLevi d r X, harrisMiddleLie d r Y⁆ = 0 := by
  apply Subtype.ext
  apply HarrisLieAlgebra.ext
  · change X.factor * 0 - 0 * X.factor = 0
    simp
  · funext i
    change (⁅(harrisOutsideLevi d r X : 𝔤), (harrisMiddleLie d r Y : 𝔤)⁆ : 𝔤).matrices i = 0
    rw [harrisMiddleLie_eq_wittLie, HarrisLieAlgebra.matrices_lie, Pi.sub_apply,
      Pi.mul_apply, Pi.mul_apply, harrisOutsideLevi_matrices, harrisWittLie_matrices]
    by_cases hi : i = d <;> simp [hi, Pi.single_eq_of_ne]

private def lineDiag (j : D) : Mat :=
  Matrix.diagonal (Pi.single j (1 : ℂ))

private def lineIndex (last : Bool) : D := if last then b else a

/-- The diagonal generator on one Witt line, with `false` for the first line. -/
def harrisWittLine (last : Bool) : 𝔩 :=
  ⟨harrisWittLie d r (lineDiag r (lineIndex r last)), by
    rw [mem_harrisWittLevi, harrisWittProjection_wittLie]
    intro i j hij
    exact Matrix.diagonal_apply_ne _ (fun h => hij (congrArg (weight a b) h))⟩

private theorem weight_ne_line (last : Bool) (i : D) (hi : i ≠ lineIndex r last) :
    weight a b i ≠ weight a b (lineIndex r last) := by
  cases last
  · change i ≠ a at hi
    change weight a b i ≠ weight a b a
    rw [weight_left]
    have h : weight a b i ≤ 0 := weight_le_zero hi
    omega
  · change i ≠ b at hi
    change weight a b i ≠ weight a b b
    rw [weight_right (harrisWitt_indices_ne r)]
    have h : 0 ≤ weight a b i := zero_le_weight hi
    omega

theorem lie_harrisWittLine_eq_zero (last : Bool) (X : 𝔩) : ⁅X, harrisWittLine d r last⁆ = 0 := by
  let Z := harrisWittProjection d r X
  let j := lineIndex r last
  have hZ : ∀ i k, weight a b i ≠ weight a b k → Z i k = 0 :=
    (mem_harrisWittLevi d r X).mp X.2
  have hc : Z * lineDiag r j = lineDiag r j * Z := by
    apply Matrix.ext
    intro i k
    rw [lineDiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hi : i = j <;> by_cases hk : k = j
    · subst i k
      simp
    · subst i
      have hz : Z j k = 0 := hZ j k (weight_ne_line r last k hk).symm
      simp [Pi.single_eq_of_ne hk, hz]
    · subst k
      have hz : Z i j = 0 := hZ i j (weight_ne_line r last i hi)
      simp [Pi.single_eq_of_ne hi, hz]
    · simp [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hk]
  apply Subtype.ext
  apply HarrisLieAlgebra.ext
  · change (X : 𝔤).factor * 0 - 0 * (X : 𝔤).factor = 0
    simp
  · funext i
    change (⁅(X : 𝔤), harrisWittLie d r (lineDiag r j)⁆ : 𝔤).matrices i = 0
    rw [HarrisLieAlgebra.matrices_lie, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply,
      harrisWittLie_matrices]
    by_cases hi : i = d
    · subst i
      have h := congrArg (e) hc
      simp only [map_mul, Z] at h
      change (e) ((e).symm ((X : 𝔤).matrices d)) * (e) (lineDiag r j) =
        (e) (lineDiag r j) * (e) ((e).symm ((X : 𝔤).matrices d)) at h
      rw [AlgEquiv.apply_symm_apply] at h
      rw [Pi.single_eq_same, h, sub_self]
    · simp [Pi.single_eq_of_ne hi]

private theorem matrix_WittLevi_blocks (X : Mat)
    (hX : ∀ i j, weight a b i ≠ weight a b j → X i j = 0) :
    X = harrisMiddleBlock r (middleSubmatrix r X) 0 +
      X a a • lineDiag r a + X b b • lineDiag r b := by
  apply Matrix.ext
  intro i j
  have h0 : a = (0 : Fin (r + 1)).castSucc := rfl
  have hmid (k : Fin r) : k.succ.castSucc ≠ a := by
    rw [h0]
    exact fun h => Fin.succ_ne_zero k ((Fin.castSucc_inj).mp h)
  have hw (k : Fin r) : weight a b k.succ.castSucc = 0 := by
    simp only [weight, ite_eq_right (hmid k), ite_eq_right (Fin.castSucc_ne_last _)]
  have hlast : weight a b b = -1 := weight_right (harrisWitt_indices_ne r)
  have h0b : (0 : Fin (r + 1)).castSucc ≠ b := Fin.castSucc_ne_last _
  have h0m (k : Fin r) : k.succ.castSucc ≠ (0 : Fin (r + 1)).castSucc := hmid k
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [harrisMiddleBlock, lineDiag, (harrisWitt_indices_ne r).symm]
    | cast j =>
      induction j using Fin.cases with
      | zero =>
        rw [← h0, hX _ _ (by rw [hlast, weight_left]; decide)]
        simp only [Matrix.add_apply, Matrix.smul_apply, harrisMiddleBlock, h0,
          harrisPositiveBlock_last_castSucc, lineDiag,
          Matrix.diagonal_apply_ne _ h0b.symm, smul_zero, add_zero]
      | succ j =>
        rw [hX _ _ (by rw [hlast, hw]; decide)]
        simp only [Matrix.add_apply, Matrix.smul_apply, harrisMiddleBlock,
          harrisPositiveBlock_last_castSucc, lineDiag,
          Matrix.diagonal_apply_ne _ (Fin.castSucc_ne_last j.succ).symm, smul_zero, add_zero]
  | cast i =>
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.lastCases with
      | last =>
        rw [← h0, hX _ _ (by rw [hlast, weight_left]; decide)]
        simp only [Matrix.add_apply, Matrix.smul_apply, harrisMiddleBlock, h0,
          harrisPositiveBlock_castSucc_last, lineDiag,
          Matrix.diagonal_apply_ne _ h0b, smul_zero, add_zero]
      | cast j =>
        induction j using Fin.cases with
        | zero =>
          simp only [← h0, Matrix.add_apply, Matrix.smul_apply, lineDiag, Matrix.diagonal_apply_eq,
            Pi.single_eq_same, Pi.single_eq_of_ne (harrisWitt_indices_ne r), smul_eq_mul, mul_one,
            mul_zero, add_zero]
          rw [harrisMiddleBlock, h0, harrisPositiveBlock_castSucc, Archimedean.UnitaryFirstBlock.firstBlock_zero_zero,
            zero_add]
        | succ j =>
          rw [← h0, hX _ _ (by rw [hw, weight_left]; decide)]
          simp only [Matrix.add_apply, Matrix.smul_apply, harrisMiddleBlock, h0,
            harrisPositiveBlock_castSucc, Archimedean.UnitaryFirstBlock.firstBlock_zero_succ,
            lineDiag, Matrix.diagonal_apply_ne _ (h0m j).symm, smul_zero, add_zero]
    | succ i =>
      induction j using Fin.lastCases with
      | last =>
        rw [hX _ _ (by rw [hlast, hw]; decide)]
        simp only [Matrix.add_apply, Matrix.smul_apply, harrisMiddleBlock,
          harrisPositiveBlock_castSucc_last, lineDiag,
          Matrix.diagonal_apply_ne _ (Fin.castSucc_ne_last i.succ), smul_zero, add_zero]
      | cast j =>
        induction j using Fin.cases with
        | zero =>
          rw [← h0, hX _ _ (by rw [hw, weight_left]; decide)]
          simp only [Matrix.add_apply, Matrix.smul_apply, harrisMiddleBlock, h0,
            harrisPositiveBlock_castSucc, Archimedean.UnitaryFirstBlock.firstBlock_succ_zero,
            lineDiag, Matrix.diagonal_apply_ne _ (h0m i), smul_zero, add_zero]
        | succ j =>
          simp only [Matrix.add_apply, Matrix.smul_apply, harrisMiddleBlock_middle,
            middleSubmatrix, Matrix.submatrix_apply, lineDiag, Matrix.diagonal, Matrix.of_apply,
            Pi.single_eq_of_ne (hmid i), Pi.single_eq_of_ne (Fin.castSucc_ne_last i.succ)]
          split <;> simp

theorem harrisWittLevi_eq_blocks (X : 𝔩) :
    X = harrisOutsideLevi d r X + harrisMiddleLie d r (middleSubmatrix r (harrisWittProjection d r X)) +
      harrisWittProjection d r X a a • harrisWittLine d r false +
      harrisWittProjection d r X b b • harrisWittLine d r true := by
  let A := harrisWittProjection d r X
  have hA := matrix_WittLevi_blocks r A ((mem_harrisWittLevi d r X).mp X.2)
  have hX : (X : 𝔤) = (harrisOutsideLevi d r X : 𝔤) + harrisWittLie d r A := by
    apply HarrisLieAlgebra.ext
    · change (X : 𝔤).factor = (X : 𝔤).factor + 0
      rw [add_zero]
    · funext i
      change (X : 𝔤).matrices i =
        (harrisOutsideLevi d r X : 𝔤).matrices i + (harrisWittLie d r A).matrices i
      rw [harrisOutsideLevi_matrices, harrisWittLie_matrices]
      by_cases hi : i = d
      · subst i
        simp only [ite_true, Pi.single_eq_same, zero_add]
        exact ((e).apply_symm_apply ((X : 𝔤).matrices d)).symm
      · simp [hi, Pi.single_eq_of_ne]
  apply Subtype.ext
  change (X : 𝔤) = (harrisOutsideLevi d r X : 𝔤) +
    (harrisMiddleLie d r (middleSubmatrix r A) : 𝔤) +
    A a a • harrisWittLie d r (lineDiag r a) + A b b • harrisWittLie d r (lineDiag r b)
  apply hX.trans
  rw [harrisMiddleLie_eq_wittLie]
  conv_lhs => rw [congrArg (harrisWittLie d r) hA]
  simp only [map_add, map_smul]
  abel

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]

theorem exists_harrisWittLine_scalar
    (σ : harrisWittLevi d r →ₗ⁅ℂ⁆ Module.End ℂ E)
    (hσ : IsIrreducibleLieRepresentation σ) (last : Bool) :
    ∃ c : ℂ, ∀ v, σ (harrisWittLine d r last) v = c • v := by
  let z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (𝔩)) :=
    ⟨ι ℂ (harrisWittLine d r last), ι_mem_center_of_lie_eq_zero _ (lie_harrisWittLine_eq_zero d r last)⟩
  refine ⟨lieCentralCharacter σ hσ z, fun v => ?_⟩
  have h := congrArg (fun A : Module.End ℂ E => A v) (lift_eq_lieCentralCharacter_smul σ hσ z)
  simpa only [z, lift_ι_apply, LinearMap.smul_apply, Module.End.one_apply] using h

end Langlands.Shimura
