import Langlands.Representation.RealReductive.Bridge.HarrisNormOneIndexDenominatorStatement

/-! # The determinant on the negative Harris root spaces -/

noncomputable section

open NumberField
open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => (E →+* ℝ)
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "S" => harrisNormOneRealReductive D C
local notation "J" => {i : Fin n // i.val < n - 1}
local notation "j₋" =>
  (⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt C.rank_gt_one) Nat.zero_lt_one⟩ : Fin n)

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem harrisGradingDiagonal_difference_eq_neg_one (τ : I) (i j : Fin n) :
    harrisNormOneGradingDiagonal D C τ i - harrisNormOneGradingDiagonal D C τ j = -1 ↔
      τ = C.distinguished ∧ i = j₋ ∧ j.val < n - 1 := by
  by_cases hτ : τ = C.distinguished
  · have hi : ¬ i.val < n - 1 ↔ i = j₋ := by
      constructor
      · intro h
        apply Fin.ext
        have hn := i.isLt
        change i.val = n - 1
        omega
      · rintro rfl
        exact lt_irrefl _
    simp only [harrisNormOneGradingDiagonal, hτ, ite_true, true_and, ← hi]
    split_ifs <;> norm_num <;> omega
  · simp [harrisNormOneGradingDiagonal, hτ, i.isLt, j.isLt]

variable {K L : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem harrisMinus_iff_matrix_support (e : L ≃ₗ⁅ℂ⁆ M) (H : HermitianGrading P)
    (hH : e H.element = fun τ : I => Matrix.diagonal (harrisNormOneGradingDiagonal D C τ))
    (X : L) : X ∈ H.minus ↔
      ∀ τ i j, ¬ (τ = C.distinguished ∧ i = j₋ ∧ j.val < n - 1) → e X τ i j = 0 := by
  rw [H.mem_minus_iff]
  let Z : M := fun τ => Matrix.diagonal (harrisNormOneGradingDiagonal D C τ)
  let Y : M := e X
  have hmap : ⁅H.element, X⁆ = -X ↔ ⁅Z, e X⁆ = -e X := by
    have hlie : e ⁅H.element, X⁆ = ⁅Z, e X⁆ :=
      (e.map_lie H.element X).trans (congrArg (fun z : M => ⁅z, e X⁆) hH)
    have hneg : e (-X) = -e X := map_neg e _
    rw [← hlie, ← hneg]
    exact e.injective.eq_iff.symm
  rw [hmap]
  have hentry (τ : I) (i j : Fin n) :
      (⁅Z, e X⁆ : M) τ i j =
        (harrisNormOneGradingDiagonal D C τ i - harrisNormOneGradingDiagonal D C τ j) *
          e X τ i j := by
    change (Matrix.diagonal (harrisNormOneGradingDiagonal D C τ) * Y τ) i j -
      (Y τ * Matrix.diagonal (harrisNormOneGradingDiagonal D C τ)) i j =
        (harrisNormOneGradingDiagonal D C τ i - harrisNormOneGradingDiagonal D C τ j) *
          Y τ i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  constructor
  · intro h τ i j hij
    have hd := mt (harrisGradingDiagonal_difference_eq_neg_one D C τ i j).mp hij
    have hX := congrArg (fun Y : M => Y τ i j) h
    rw [hentry] at hX
    change _ = -(e X τ i j) at hX
    have hzero :
        (harrisNormOneGradingDiagonal D C τ i - harrisNormOneGradingDiagonal D C τ j + 1) *
          e X τ i j = 0 := by rw [add_mul, hX, one_mul, neg_add_cancel]
    exact (mul_eq_zero.mp hzero).resolve_left (fun h => hd (eq_neg_of_add_eq_zero_left h))
  · intro h
    funext τ
    apply Matrix.ext
    intro i j
    rw [hentry]
    change _ = -(e X τ i j)
    by_cases hij : τ = C.distinguished ∧ i = j₋ ∧ j.val < n - 1
    · rw [(harrisGradingDiagonal_difference_eq_neg_one D C τ i j).mpr hij, neg_one_mul]
    · rw [h τ i j hij, mul_zero, neg_zero]

private def harrisLowerRow : (J → ℂ) →ₗ[ℂ] M where
  toFun x τ := Matrix.of fun i j => if τ = C.distinguished ∧ i = j₋ then
    if hj : j.val < n - 1 then x ⟨j, hj⟩ else 0 else 0
  map_add' x y := by
    funext τ
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' z x := by
    funext τ
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply]
    split_ifs <;> simp

private def harrisMinusCoordinates (e : L ≃ₗ⁅ℂ⁆ M) (H : HermitianGrading P)
    (hH : e H.element = fun τ : I => Matrix.diagonal (harrisNormOneGradingDiagonal D C τ)) :
    H.minus ≃ₗ[ℂ] (J → ℂ) := by
  let readRow (X : H.minus) (j : J) : ℂ := e X.val C.distinguished j₋ j.val
  let insertRow (x : J → ℂ) : H.minus := by
    let Y : M := harrisLowerRow D C x
    let X : L := e.symm Y
    refine ⟨X, (harrisMinus_iff_matrix_support D C e H hH X).mpr ?_⟩
    intro τ i j hij
    have hXY : (e X : M) = Y := e.apply_symm_apply Y
    rw [hXY]
    change harrisLowerRow D C x τ i j = 0
    by_cases h : τ = C.distinguished ∧ i = j₋
    · have hj : ¬ j.val < n - 1 := fun hj => hij ⟨h.1, h.2, hj⟩
      simp [harrisLowerRow, h, hj]
    · simp [harrisLowerRow, h]
  refine
    { toFun := readRow
      invFun := insertRow
      map_add' := ?_
      map_smul' := ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro X Y
    funext j
    change e (X.val + Y.val) C.distinguished j₋ j.val =
      e X.val C.distinguished j₋ j.val + e Y.val C.distinguished j₋ j.val
    simp only [map_add, Pi.add_apply, Matrix.add_apply]
  · intro z X
    funext j
    change e (z • X.val) C.distinguished j₋ j.val = z • e X.val C.distinguished j₋ j.val
    simp only [map_smul, Pi.smul_apply, Matrix.smul_apply]
  · intro X
    apply Subtype.ext
    apply e.injective
    change e (e.symm (harrisLowerRow D C (fun j => e X.val C.distinguished j₋ j.val))) = e X.val
    rw [e.apply_symm_apply]
    funext τ
    apply Matrix.ext
    intro i j
    by_cases h : τ = C.distinguished ∧ i = j₋ ∧ j.val < n - 1
    · obtain ⟨rfl, rfl, hj⟩ := h
      simp [harrisLowerRow, hj]
    · rw [(harrisMinus_iff_matrix_support D C e H hH _).mp X.property τ i j h]
      by_cases h' : τ = C.distinguished ∧ i = j₋
      · have hj : ¬ j.val < n - 1 := fun hj => h ⟨h'.1, h'.2, hj⟩
        simp [harrisLowerRow, h', hj]
      · simp [harrisLowerRow, h']
  · intro x
    funext j
    let Y : M := harrisLowerRow D C x
    change e (e.symm Y) C.distinguished j₋ j.val = x j
    rw [e.apply_symm_apply Y]
    change harrisLowerRow D C x C.distinguished j₋ j.val = x j
    simp [harrisLowerRow, j.property]

/-- The negative root coordinates diagonalize the compact adjoint action. -/
theorem harrisNormOneIndexDenominator : HarrisNormOneIndexDenominatorStatement D C := by
  let : Module.Finite ℚ A := D.finite_rat
  intro e H hH hAd k d hk
  let ε := harrisMinusCoordinates D C e H hH
  have hki (τ : I) :
      pointMatrices D C k.val⁻¹.val τ = Matrix.diagonal (fun i => (↑(d τ i)⁻¹ : ℂ)) := by
    have hprod :
        pointMatrices D C k.val.val τ * pointMatrices D C k.val⁻¹.val τ = 1 := by
      have h := congrFun (pointMatrices_mul D C k.val.val k.val.val⁻¹).symm τ
      simpa only [mul_inv_cancel, show pointMatrices D C 1 = 1 from
        (D.realMatrixEquiv C).map_one, Pi.one_apply, Pi.mul_apply, Subgroup.coe_inv] using h
    have hdiag :
        Matrix.diagonal (fun i => (↑(d τ i)⁻¹ : ℂ)) * pointMatrices D C k.val.val τ = 1 := by
      rw [hk τ, Matrix.diagonal_mul_diagonal]
      simp
    rw [← Matrix.one_mul (pointMatrices D C k.val⁻¹.val τ), ← hdiag, mul_assoc, hprod, mul_one]
  have hweight (X : H.minus) (j : J) :
      ε (H.minusAd k X) j =
        (d C.distinguished j₋ : ℂ) * (↑(d C.distinguished j.val)⁻¹ : ℂ) * ε X j := by
    change e ((S).complexAdjoint k.val X.val) C.distinguished j₋ j.val = _
    rw [hAd]
    change (pointMatrices D C k.val.val C.distinguished * e X.val C.distinguished *
      pointMatrices D C k.val⁻¹.val C.distinguished) j₋ j.val = _
    rw [hk, hki, Matrix.mul_diagonal, Matrix.diagonal_mul]
    change _ = _ * _ * e X.val C.distinguished j₋ j.val
    ring
  let b := (Pi.basisFun ℂ J).map ε.symm
  have hmatrix : LinearMap.toMatrix b b ((1 : Module.End ℂ H.minus) - H.minusAd k) =
      Matrix.diagonal (fun j : J =>
        1 - (d C.distinguished j₋ : ℂ) * (↑(d C.distinguished j.val)⁻¹ : ℂ)) := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix_apply]
    let X : H.minus := ε.symm (Pi.basisFun ℂ J j)
    change ε (((1 : Module.End ℂ H.minus) - H.minusAd k) X) i = _
    have hsub : ε (((1 : Module.End ℂ H.minus) - H.minusAd k) X) =
        ε X - ε (H.minusAd k X) :=
      map_sub ε.toLinearMap X (H.minusAd k X)
    have hX : ε X = Pi.basisFun ℂ J j := ε.apply_symm_apply _
    rw [hsub, Pi.sub_apply, hweight, hX, Pi.basisFun_apply, Pi.single_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  rw [← LinearMap.det_toMatrix b, hmatrix, Matrix.det_diagonal]

end Langlands.RealReductive.Bridge
