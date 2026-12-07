import Langlands.Shimura.PEL.HarrisKottwitzDualHighestWeight
import Langlands.Shimura.Coefficients.SimilitudeIdempotentTorus
import Langlands.Shimura.Unitary.ComplexMatrixInvolution
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Integral diagonal weights of the Harris contragredient

The diagonal matrix directions are tangents of one-coordinate tori in
the split complex similitude algebra. This gives integrality of each
coordinate of the dominant weight of the dual coefficient. The paired
torus for the identity matrix at a real place also gives the inverse
coefficient character on the scalar circle at that place.
-/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open NumberField Algebra
open scoped TensorProduct

universe u v w a

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution Langlands.Archimedean.Kostant
open scoped Classical

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "G" => D.rationalInvolution
local notation "B" => ℂ ⊗[ℚ] A
local notation "e" => C.complexMatrixEquiv D.totallyRealBasis

private theorem complexMatrixEquiv_realToComplex (X : ℝ ⊗[ℚ] A) (i : I) :
    e (changeCoefficients (Complex.ofRealAm.restrictScalars ℚ) X) i =
      (D.realMatrixEquiv C X i, (D.realMatrixEquiv C X i).map star) := by
  have ht : baseChangeTowerEquiv ℚ ℝ ℂ A
      (changeCoefficients (Complex.ofRealAm.restrictScalars ℚ) X) = (1 : ℂ) ⊗ₜ[ℝ] X := by
    induction X using TensorProduct.inductionOn with
    | tmul r a =>
      simp only [changeCoefficients_tmul, baseChangeTowerEquiv_tmul]
      have hr : (Complex.ofRealAm.restrictScalars ℚ) r = r • (1 : ℂ) :=
        Algebra.algebraMap_eq_smul_one r
      rw [hr, TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add X Y hX hY => simp only [map_add, hX, hY, TensorProduct.tmul_add]
  rw [HarrisSignatureCharts.complexMatrixEquiv, AlgEquiv.trans_apply, ht,
    HarrisSignatureCharts.iteratedComplexMatrixEquiv_tmul, one_smul, one_smul]
  rfl

private theorem complexMatrixEquiv_complexLieLinear_fst (x : D.complexLieAlgebra) (i : I) :
    (e (D.complexLieLinear x) i).1 = (D.complexLieChartEquiv C x).matrices i := by
  induction x using TensorProduct.inductionOn with
  | tmul z X =>
    rw [D.complexLieLinear_tmul, map_smul, D.complexLieChartEquiv_tmul]
    change z • (e (changeCoefficients (Complex.ofRealAm.restrictScalars ℚ) (X : ℝ ⊗[ℚ] A)) i).1 =
      z • D.realMatrixEquiv C X i
    rw [complexMatrixEquiv_realToComplex D C]
  | add X Y hX hY =>
    rw [map_add, map_add, map_add]
    change (e (D.complexLieLinear X) i).1 + (e (D.complexLieLinear Y) i).1 =
      (D.complexLieChartEquiv C X).matrices i + (D.complexLieChartEquiv C Y).matrices i
    rw [hX, hY]

private theorem complexLieLinear_add_involution (x : D.complexLieAlgebra) :
    D.complexLieLinear x + (G).baseChange ℂ (D.complexLieLinear x) =
      algebraMap ℂ B (D.complexLieChartEquiv C x).factor := by
  induction x using TensorProduct.inductionOn with
  | tmul z X =>
    rw [D.complexLieLinear_tmul, ((G).baseChange ℂ).apply_smul, ← smul_add,
      D.complexLieChartEquiv_tmul]
    let c := ((G).baseChange ℝ).lieMultiplier D.injective_algebraMap_real X
    have hX := ((G).baseChange ℝ).add_apply_eq_lieMultiplier D.injective_algebraMap_real X
    change z • (changeCoefficients (Complex.ofRealAm.restrictScalars ℚ) (X : ℝ ⊗[ℚ] A) +
      (G).baseChange ℂ (changeCoefficients (Complex.ofRealAm.restrictScalars ℚ) (X : ℝ ⊗[ℚ] A))) =
      algebraMap ℂ B (z * (c : ℂ))
    rw [← changeCoefficients_involution, ← map_add, hX, changeCoefficients_scalar, Algebra.smul_def,
      _root_.map_mul]
    rfl
  | add X Y hX hY =>
    rw [map_add, ((G).baseChange ℂ).apply_add, map_add]
    change D.complexLieLinear X + D.complexLieLinear Y +
      ((G).baseChange ℂ (D.complexLieLinear X) + (G).baseChange ℂ (D.complexLieLinear Y)) =
      algebraMap ℂ B ((D.complexLieChartEquiv C X).factor + (D.complexLieChartEquiv C Y).factor)
    rw [map_add, ← hX, ← hY]
    abel

private theorem complexMatrixEquiv_involution_apply (X : B) (i : I) :
    e ((G).baseChange ℂ X) i =
      (ComplexMatrix.signatureTranspose n (if i = C.distinguished then n - 1 else n) (e X i).2,
       ComplexMatrix.signatureTranspose n (if i = C.distinguished then n - 1 else n) (e X i).1) := by
  rw [C.complexMatrixEquiv_involution D.totallyRealBasis]
  exact ComplexMatrix.splitSignatureInvolution_apply n _ (e X i)

private theorem exists_paired_idempotent_of_matrix_idempotent (X : GLProd ℂ (fun _ : I => n))
    (hX : X * X = X) :
    ∃ P : B, P * P = P ∧ Commute P ((G).baseChange ℂ P) ∧
      (D.complexLieLinear ((D.complexLieChartEquiv C).symm (HarrisLieAlgebra.mk 0 X)) =
        P - (G).baseChange ℂ P) ∧ ∀ i, e P i = (X i, 0) := by
  let P := (e).symm (fun i => (X i, 0))
  have hP (i : I) : e P i = (X i, 0) := congrFun ((e).apply_symm_apply _) i
  have hQ (i : I) : e ((G).baseChange ℂ P) i =
      (0, ComplexMatrix.signatureTranspose n (if i = C.distinguished then n - 1 else n) (X i)) := by
    rw [complexMatrixEquiv_involution_apply D C, hP]
    congr 1
    ext p q
    simp
  refine ⟨P, ?_, ?_, ?_, hP⟩
  · apply (e).injective
    rw [_root_.map_mul]
    funext i
    change e P i * e P i = e P i
    rw [hP]
    exact Prod.ext (congrFun hX i) (mul_zero _)
  · change P * (G).baseChange ℂ P = (G).baseChange ℂ P * P
    apply (e).injective
    rw [_root_.map_mul, _root_.map_mul]
    funext i
    change e P i * e ((G).baseChange ℂ P) i = e ((G).baseChange ℂ P) i * e P i
    rw [hP, hQ]
    exact Prod.ext ((mul_zero _).trans (zero_mul _).symm) ((zero_mul _).trans (mul_zero _).symm)
  · let x := (D.complexLieChartEquiv C).symm (HarrisLieAlgebra.mk 0 X)
    have hx : D.complexLieChartEquiv C x = HarrisLieAlgebra.mk 0 X :=
      (D.complexLieChartEquiv C).apply_symm_apply _
    have hA : D.complexLieLinear x + (G).baseChange ℂ (D.complexLieLinear x) = 0 := by
      rw [complexLieLinear_add_involution D C, hx, HarrisLieAlgebra.factor_mk, map_zero]
    apply (e).injective
    funext i
    have hF : (e (D.complexLieLinear x) i).1 = X i := by
      rw [complexMatrixEquiv_complexLieLinear_fst D C, hx, HarrisLieAlgebra.matrices_mk]
    have hS := congrArg (fun y : B => (e y i).2) hA
    rw [map_add, map_zero] at hS
    change (e (D.complexLieLinear x) i).2 + (e ((G).baseChange ℂ (D.complexLieLinear x)) i).2 = 0 at hS
    rw [complexMatrixEquiv_involution_apply D C, hF] at hS
    change e (D.complexLieLinear x) i = e (P - (G).baseChange ℂ P) i
    rw [map_sub]
    change e (D.complexLieLinear x) i = e P i - e ((G).baseChange ℂ P) i
    rw [hP, hQ]
    exact Prod.ext (hF.trans (sub_zero _).symm)
      ((eq_neg_of_add_eq_zero_left hS).trans (zero_sub _).symm)

private def placeIdempotent (i : I) : GLProd ℂ (fun _ : I => n) :=
  fun j => if j = i then 1 else 0

omit [NumberField E] [IsTotallyReal E] in
private theorem placeIdempotent_mul_self (i : I) :
    placeIdempotent (n := n) i * placeIdempotent i = placeIdempotent i := by
  funext j
  change placeIdempotent i j * placeIdempotent i j = placeIdempotent (n := n) i j
  by_cases hj : j = i <;> simp [placeIdempotent, hj]

private theorem pointsMap_eq_pairedIdempotentPoint_of_placeScalar
    (g : (G).Points ℝ) (hν : multiplier G g = 1) (i : I) (u : Circle)
    (hg : ∀ j : I, pointMatrices D C g j = if j = i then (u : ℂ) • 1 else 1)
    (P : B) (hP : P * P = P) (hPc : Commute P ((G).baseChange ℂ P))
    (hChart : ∀ j, e P j = (placeIdempotent i j, 0)) :
    (G).pointsMap (Complex.ofRealAm.restrictScalars ℚ) g =
      (G).pairedIdempotentPoint P hP hPc (Circle.toUnits u) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change changeCoefficients (Complex.ofRealAm.restrictScalars ℚ) g.realElement =
      (((G).pairedIdempotentPoint P hP hPc (Circle.toUnits u)).val.1 : B)
    rw [pairedIdempotentPoint_val]
    apply (e).injective
    rw [_root_.map_mul, map_add, map_add, _root_.map_one, map_smul, map_smul]
    funext j
    rw [complexMatrixEquiv_realToComplex D C]
    change (pointMatrices D C g j, (pointMatrices D C g j).map star) =
      (1 + ((u : ℂ) - 1) • e P j) *
        (1 + ((↑((Circle.toUnits u)⁻¹) : ℂ) - 1) • e ((G).baseChange ℂ P) j)
    rw [complexMatrixEquiv_involution_apply D C, hChart, hg]
    have hInv : (↑((Circle.toUnits u)⁻¹) : ℂ) = star (u : ℂ) := by
      rw [← map_inv]
      exact Circle.coe_inv_eq_conj u
    rw [hInv]
    by_cases hj : j = i
    · subst j
      simp only [placeIdempotent, ite_eq_left True.intro]
      have hOne : ComplexMatrix.signatureTranspose n
          (if i = C.distinguished then n - 1 else n) 1 = 1 := by
        simp [ComplexMatrix.signatureTranspose, signatureMatrix_sq]
      have hZero : ComplexMatrix.signatureTranspose n
          (if i = C.distinguished then n - 1 else n) 0 = 0 := by
        simp [ComplexMatrix.signatureTranspose]
      rw [hOne, hZero]
      have hMap : (((u : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).map star) =
          star (u : ℂ) • 1 := by
        ext p q
        by_cases hp : p = q <;> simp [hp]
      rw [hMap]
      apply Prod.ext <;> simp [Prod.smul_mk, sub_smul]
    · apply Prod.ext <;>
        simp [hj, placeIdempotent, ComplexMatrix.signatureTranspose, Matrix.map_one, Prod.smul_mk]
  · change Points.multiplier G ℂ ((G).pointsMap (Complex.ofRealAm.restrictScalars ℚ) g) = 1
    rw [pointsMap_multiplier, show Points.multiplier G ℝ g = 1 from hν, _root_.map_one]

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "V" => ℂ ⊗[L] W
local notation "T" => ℂ ⊗[L] (L ⊗[ℚ] A)
local notation "τ" => ((G).baseChange L).baseChange ℂ

omit [IsScalarTower E F A] in
private theorem pairedIdempotent_tangent (Q : T) :
    (Q - τ Q) + τ (Q - τ Q) = algebraMap ℂ T 0 := by
  rw [show τ (Q - τ Q) = τ Q - τ (τ Q) from (τ).linear.map_sub _ _]
  rw [(τ).apply_apply, map_zero]
  abel

private theorem coefficientLie_chart_eq_pairedTangent (X : GLProd ℂ (fun _ : I => n))
    (P : B)
    (hP : D.complexLieLinear ((D.complexLieChartEquiv C).symm (HarrisLieAlgebra.mk 0 X)) =
      P - (G).baseChange ℂ P) :
    let Q := towerMap L ℂ P
    D.coefficientLie ρ ((D.complexLieChartEquiv C).symm (HarrisLieAlgebra.mk 0 X)) =
      ρ.tangentDifferential (Q - τ Q) 0 (pairedIdempotent_tangent D Q) := by
  let z := (D.complexLieChartEquiv C).symm (HarrisLieAlgebra.mk 0 X)
  let Q := towerMap L ℂ P
  have hZ : (D.complexTowerLie L z : T) = Q - τ Q := by
    change towerMap L ℂ (D.complexLieLinear z) = _
    rw [show D.complexLieLinear z = P - (G).baseChange ℂ P from hP, map_sub, towerMap_involution]
  dsimp only
  rw [D.coefficientLie_apply, ρ.differential_apply]
  apply ρ.tangentDifferential_congr _ _ hZ
  apply (τ).lieMultiplier_eq (D.injective_algebraMap_complex L)
  rw [hZ]
  exact pairedIdempotent_tangent D Q

private theorem pairedTangent_dualEigenfunctional (X : GLProd ℂ (fun _ : I => n))
    (P : B)
    (hP : D.complexLieLinear ((D.complexLieChartEquiv C).symm (HarrisLieAlgebra.mk 0 X)) =
      P - (G).baseChange ℂ P)
    (f : Module.Dual ℂ V) (b : ℂ)
    (hb : harrisCoefficientDualMatrixLie D C ρ X f = b • f) (x : V) :
    let Q := towerMap L ℂ P
    f (ρ.tangentDifferential (Q - τ Q) 0 (pairedIdempotent_tangent D Q) x) = -b * f x := by
  have he := congrArg (fun ℓ : Module.Dual ℂ V => ℓ x) hb
  change harrisCoefficientDualMatrixLie D C ρ X f x = b * f x at he
  rw [harrisCoefficientDualMatrixLie_apply] at he
  change -f (D.coefficientLie ρ ((D.complexLieChartEquiv C).symm (HarrisLieAlgebra.mk 0 X)) x) =
    b * f x at he
  rw [coefficientLie_chart_eq_pairedTangent D C ρ X P hP] at he
  exact (neg_eq_iff_eq_neg.mp he).trans (neg_mul _ _).symm

/-- In the dual coefficient, a matrix idempotent acts on any eigenfunctional by an integer. -/
theorem exists_int_eigenvalue_harrisCoefficientDualMatrixLie (X : GLProd ℂ (fun _ : I => n))
    (hX : X * X = X) (f : Module.Dual ℂ V) (hf : f ≠ 0) (b : ℂ)
    (hb : harrisCoefficientDualMatrixLie D C ρ X f = b • f) :
    ∃ m : ℤ, b = (m : ℂ) := by
  obtain ⟨P, hP, hPc, hz, _⟩ := exists_paired_idempotent_of_matrix_idempotent D C X hX
  let Q := towerMap L ℂ P
  have hQ : Q * Q = Q := by
    change towerMap L ℂ P * towerMap L ℂ P = towerMap L ℂ P
    rw [← _root_.map_mul, hP]
  have hQσ : τ Q = towerMap L ℂ ((G).baseChange ℂ P) := (towerMap_involution G L ℂ P).symm
  have hQc : Commute Q (τ Q) := by
    rw [hQσ]
    exact hPc.map (towerMap L ℂ)
  obtain ⟨m, hm⟩ := exists_int_eigenvalue_tangentDifferential_pairedIdempotent ρ Q hQ hQc
    (pairedIdempotent_tangent D Q) f hf (-b) (pairedTangent_dualEigenfunctional D C ρ X P hz f b hb)
  exact ⟨-m, by rw [Int.cast_neg, ← hm, neg_neg]⟩

/-- On a central circle point at one real place, the inverse coefficient character
is the circle character with exponent the sum of the dual highest-weight coordinates there. -/
theorem inv_centralCharacter_eq_zpow_sum_harrisCoefficientDualHighestWeight
    (χ : Subgroup.center ((G).Points ℝ) →* ℂˣ)
    (hχ : HasCentralCharacter G (D.coefficientRepresentation ρ) χ)
    (f : Module.Dual ℂ V) (wt : I → Fin n → ℤ)
    (hf : IsProductHighestWeightVector (harrisCoefficientDualMatrixLie D C ρ)
      (fun i p => (wt i p : ℂ)) f)
    (z : Subgroup.center ((G).Points ℝ)) (hν : multiplier G z.val = 1)
    (i : I) (u : Circle)
    (hz : ∀ j : I, pointMatrices D C z.val j = if j = i then (u : ℂ) • 1 else 1) :
    (χ z)⁻¹ = Circle.toUnits u ^ (∑ p, wt i p) := by
  let X := placeIdempotent (n := n) i
  let m := ∑ p, wt i p
  have hdiag : ∀ (j : I) (p q : Fin n), p ≠ q → X j p q = 0 := by
    intro j p q hpq
    by_cases hj : j = i <;> simp [X, placeIdempotent, hj, hpq]
  have hb : harrisCoefficientDualMatrixLie D C ρ X f = (m : ℂ) • f := by
    have hEntry (j : I) (p : Fin n) : X j p p = if j = i then 1 else 0 := by
      by_cases hj : j = i <;> simp [X, placeIdempotent, hj]
    have hsum : (∑ j, ∑ p, (wt j p : ℂ) * X j p p) = (m : ℂ) := by
      simp [hEntry, m, mul_ite, Finset.sum_ite_irrel, Int.cast_sum]
    rw [← hsum]
    exact hf.2.2 X hdiag
  obtain ⟨P, hP, hPc, hT, hChart⟩ :=
    exists_paired_idempotent_of_matrix_idempotent D C X (placeIdempotent_mul_self i)
  let Q := towerMap L ℂ P
  have hQ : Q * Q = Q := by
    change towerMap L ℂ P * towerMap L ℂ P = towerMap L ℂ P
    rw [← _root_.map_mul, hP]
  have hQc : Commute Q (τ Q) := by
    rw [show τ Q = towerMap L ℂ ((G).baseChange ℂ P) from (towerMap_involution G L ℂ P).symm]
    exact hPc.map (towerMap L ℂ)
  have hPoint := pointsMap_eq_pairedIdempotentPoint_of_placeScalar D C z.val hν i u hz P hP hPc hChart
  have hTower :
      (G).towerPoints L ℂ ((G).pairedIdempotentPoint P hP hPc (Circle.toUnits u)) =
        ((G).baseChange L).pairedIdempotentPoint Q hQ hQc (Circle.toUnits u) := by
    apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      change towerMap L ℂ (((G).pairedIdempotentPoint P hP hPc (Circle.toUnits u)).val.1 : B) =
        ((((G).baseChange L).pairedIdempotentPoint Q hQ hQc (Circle.toUnits u)).val.1 : T)
      rw [pairedIdempotentPoint_val, pairedIdempotentPoint_val, _root_.map_mul, map_add, map_add,
        _root_.map_one, map_smul, map_smul, towerMap_involution]
    · rfl
  have hEig (x : V) :
      f (ρ.tangentDifferential (Q - τ Q) 0 (pairedIdempotent_tangent D Q) x) =
        ((-m : ℤ) : ℂ) * f x := by
    rw [Int.cast_neg]
    exact pairedTangent_dualEigenfunctional D C ρ X P hT f (m : ℂ) hb x
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h
    exact hf.1 (LinearMap.ext h)
  have he := apply_act_pairedIdempotentPoint_of_tangentDifferential ρ Q hQ hQc
    (pairedIdempotent_tangent D Q) f (-m) hEig (Circle.toUnits u) x
  rw [← hTower, ← hPoint] at he
  change f (D.coefficientRepresentation ρ z.val x) = _ at he
  rw [hχ z x, map_smul, smul_eq_mul] at he
  apply inv_injective
  rw [inv_inv, ← zpow_neg]
  exact Units.ext (mul_right_cancel₀ hx he)

/-- A complex Laurent polynomial is determined by its values on the unit circle. -/
private theorem laurent_eq_of_eval_circle {p q : LaurentPolynomial ℂ}
    (h : ∀ u : Circle, AlgebraicCurve.laurentEval (S := ℂ) (Circle.toUnits u) p =
      AlgebraicCurve.laurentEval (S := ℂ) (Circle.toUnits u) q) :
    p = q := by
  have : Infinite (Set.Ioc (-Real.pi) Real.pi) :=
    (Set.Ioc_infinite (by linarith [Real.pi_pos])).to_subtype
  have : Infinite Circle :=
    Infinite.of_injective Circle.argEquiv.symm Circle.argEquiv.symm.injective
  apply sub_eq_zero.mp
  obtain ⟨d, r, hr⟩ := LaurentPolynomial.exists_T_pow (p - q)
  have hr0 : r = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinj : Function.Injective (fun u : Circle => (u : ℂ)) := fun x y hxy =>
      Circle.coe_injective hxy
    apply (Set.infinite_range_of_injective hinj).mono
    rintro _ ⟨u, rfl⟩
    have he := congrArg (AlgebraicCurve.laurentEval (S := ℂ) (Circle.toUnits u)) hr
    rw [_root_.map_mul, map_sub, h u, sub_self, zero_mul] at he
    change LaurentPolynomial.eval₂ (algebraMap ℂ ℂ) (Circle.toUnits u)
      (Polynomial.toLaurent r) = 0 at he
    rw [LaurentPolynomial.eval₂_toLaurent, Algebra.algebraMap_self] at he
    exact he
  have hm : (p - q) * LaurentPolynomial.T (d : ℤ) = 0 := by
    rw [← hr, hr0, map_zero]
  exact (LaurentPolynomial.isUnit_T (R := ℂ) (d : ℤ)).mul_left_eq_zero.mp hm

/-- Suppose that every circle point at one real place is a central real point of
multiplier one. Then the identity matrix at that place acts on the whole dual coefficient by
the sum of the dual highest-weight coordinates there. -/
theorem harrisCoefficientDualMatrixLie_placeIdentity
    (χ : Subgroup.center ((G).Points ℝ) →* ℂˣ)
    (hχ : HasCentralCharacter G (D.coefficientRepresentation ρ) χ)
    (f : Module.Dual ℂ V) (wt : I → Fin n → ℤ)
    (hf : IsProductHighestWeightVector (harrisCoefficientDualMatrixLie D C ρ)
      (fun i p => (wt i p : ℂ)) f)
    (i : I)
    (hcentre : ∀ u : Circle, ∃ z : Subgroup.center ((G).Points ℝ), multiplier G z.val = 1 ∧
      ∀ j : I, pointMatrices D C z.val j = if j = i then (u : ℂ) • 1 else 1) :
    harrisCoefficientDualMatrixLie D C ρ (fun j => if j = i then 1 else 0) =
      ((∑ p, wt i p : ℤ) : ℂ) • 1 := by
  let X := placeIdempotent (n := n) i
  obtain ⟨P, hP, hPc, hT, hChart⟩ :=
    exists_paired_idempotent_of_matrix_idempotent D C X (placeIdempotent_mul_self i)
  let Q := towerMap L ℂ P
  have hQ : Q * Q = Q := by
    change towerMap L ℂ P * towerMap L ℂ P = towerMap L ℂ P
    rw [← _root_.map_mul, hP]
  have hQc : Commute Q (τ Q) := by
    rw [show τ Q = towerMap L ℂ ((G).baseChange ℂ P) from (towerMap_involution G L ℂ P).symm]
    exact hPc.map (towerMap L ℂ)
  have hCircle (u : Circle) (x : V) :
      ρ.act ℂ (((G).baseChange L).pairedIdempotentPoint Q hQ hQc (Circle.toUnits u)) x =
        (Circle.toUnits u ^ (-∑ p, wt i p) : ℂˣ) • x := by
    obtain ⟨z, hν, hz⟩ := hcentre u
    have hPoint :=
      pointsMap_eq_pairedIdempotentPoint_of_placeScalar D C z.val hν i u hz P hP hPc hChart
    have hTower :
        (G).towerPoints L ℂ ((G).pairedIdempotentPoint P hP hPc (Circle.toUnits u)) =
          ((G).baseChange L).pairedIdempotentPoint Q hQ hQc (Circle.toUnits u) := by
      apply Subtype.ext
      apply Prod.ext
      · apply Units.ext
        change towerMap L ℂ (((G).pairedIdempotentPoint P hP hPc (Circle.toUnits u)).val.1 : B) =
          ((((G).baseChange L).pairedIdempotentPoint Q hQ hQc (Circle.toUnits u)).val.1 : T)
        rw [pairedIdempotentPoint_val, pairedIdempotentPoint_val, _root_.map_mul, map_add, map_add,
          _root_.map_one, map_smul, map_smul, towerMap_involution]
      · rfl
    have hinv := inv_centralCharacter_eq_zpow_sum_harrisCoefficientDualHighestWeight
      D C ρ χ hχ f wt hf z hν i u hz
    rw [← hTower, ← hPoint]
    change D.coefficientRepresentation ρ z.val x = _
    rw [hχ z x, zpow_neg, ← hinv, inv_inv, Units.smul_def]
  have hAll (x : V) (u : ℂˣ) :
      ρ.act ℂ (((G).baseChange L).pairedIdempotentPoint Q hQ hQc u) x =
        (u ^ (-∑ p, wt i p) : ℂˣ) • x := by
    apply sub_eq_zero.mp
    by_contra hne
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero ℂ hne
    obtain ⟨q, hq⟩ := exists_laurentEval_pairedIdempotent ρ Q hQ hQc ℓ x
    have hC (v : ℂˣ) :
        AlgebraicCurve.laurentEval (S := ℂ) v (LaurentPolynomial.C (ℓ x)) = ℓ x :=
      LaurentPolynomial.eval₂_C _ _ _
    have hqC : q = LaurentPolynomial.C (ℓ x) * LaurentPolynomial.T (-∑ p, wt i p) := by
      apply laurent_eq_of_eval_circle
      intro w
      rw [hq, hCircle w x, _root_.map_mul, hC, AlgebraicCurve.laurentEval_T, Units.smul_def,
        map_smul, smul_eq_mul, mul_comm]
    apply hℓ
    rw [map_sub, ← hq u, hqC, _root_.map_mul, hC, AlgebraicCurve.laurentEval_T, Units.smul_def,
      map_smul, smul_eq_mul, mul_comm, sub_self]
  have hLie := coefficientLie_chart_eq_pairedTangent D C ρ X P hT
  apply LinearMap.ext
  intro g
  apply LinearMap.ext
  intro x
  rw [harrisCoefficientDualMatrixLie_apply]
  change -g (D.coefficientLie ρ ((D.complexLieChartEquiv C).symm (HarrisLieAlgebra.mk 0 X)) x) = _
  rw [hLie]
  rw [tangentDifferential_pairedIdempotent ρ Q hQ hQc (pairedIdempotent_tangent D Q) x
    (-∑ p, wt i p) (hAll x)]
  simp only [map_smul, smul_eq_mul, LinearMap.smul_apply, Module.End.one_apply, Int.cast_neg,
    neg_mul, neg_neg]

/-- The shift by the half-sum of upper triangular positive roots at each real place. -/
def harrisShiftedWeight (wt : I → Fin n → ℤ) (i : I) (p : Fin n) : ℝ :=
  (wt i p : ℝ) + ((n : ℝ) - 1) / 2 - (p.val : ℝ)

/-- The highest weight of the Harris contragredient has integral coordinates and is weakly
decreasing in each matrix factor. Its shifted coordinates are strictly decreasing. -/
theorem exists_harrisCoefficientDualIntegralHighestWeight [FiniteDimensional L W]
    (hρ : IsIrreducibleCoefficient D ρ) :
    ∃ (f : Module.Dual ℂ V) (wtInt : I → Fin n → ℤ),
      IsProductHighestWeightVector (harrisCoefficientDualMatrixLie D C ρ)
        (fun i p => (wtInt i p : ℂ)) f ∧
      (∀ i, Antitone (wtInt i)) ∧ ∀ i, StrictAnti (harrisShiftedWeight wtInt i) := by
  obtain ⟨f, wt, hf, hdiff, _⟩ := exists_harrisCoefficientDualHighestWeight D C ρ hρ
  have hcoords (i : I) (p : Fin n) : ∃ m : ℤ, wt i p = (m : ℂ) := by
    let d (j : I) (q : Fin n) : ℂ := if j = i then if q = p then 1 else 0 else 0
    let X : GLProd ℂ (fun _ : I => n) := fun j => Matrix.diagonal (d j)
    have hX : X * X = X := by
      funext j
      change Matrix.diagonal (d j) * Matrix.diagonal (d j) = Matrix.diagonal (d j)
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext q
      by_cases hj : j = i <;> by_cases hq : q = p <;> simp [d, hj, hq]
    apply exists_int_eigenvalue_harrisCoefficientDualMatrixLie D C ρ X hX f hf.1
    have he := hf.2.2 X (fun _ _ _ hpq => Matrix.diagonal_apply_ne _ hpq)
    have hsum : (∑ j, ∑ q, wt j q * X j q q) = wt i p := by
      simp [X, d, mul_ite]
    rwa [hsum] at he
  choose wtInt hInt using hcoords
  have hwt : (fun i p => (wtInt i p : ℂ)) = wt := funext fun i => funext fun p => (hInt i p).symm
  have hmono (i : I) : Antitone (wtInt i) := by
    intro p q hpq
    rcases eq_or_lt_of_le hpq with rfl | hpq
    · exact le_rfl
    · obtain ⟨k, hk⟩ := hdiff i p q hpq
      rw [hInt i p, hInt i q] at hk
      have hk' : wtInt i p - wtInt i q = (k : ℤ) := by exact_mod_cast hk
      omega
  refine ⟨f, wtInt, hwt.symm ▸ hf, hmono, fun i p q hpq => ?_⟩
  have hw : (wtInt i q : ℝ) ≤ (wtInt i p : ℝ) := Int.cast_le.mpr (hmono i hpq.le)
  have hpq' : (p.val : ℝ) < (q.val : ℝ) := Nat.cast_lt.mpr hpq
  dsimp only [harrisShiftedWeight]
  linarith

end Langlands.Shimura.KottwitzReal
