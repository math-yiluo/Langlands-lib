import Langlands.Representation.Archimedean.RankOneQuadricGeneration
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.Derivation.Lie

/-! # Projective vector and covector actions on polynomials -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean.RankOneQuadric

open MvPolynomial
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "A" => J ⊕ J
local notation "P" => MvPolynomial A ℂ
local notation "Mat" => Matrix (Option J) (Option J) ℂ

private def coordinateIndex : Bool → J → A
  | false, i => Sum.inl i
  | true, i => Sum.inr i

/-- The projective vectors have final coordinate one. -/
def normalizedCoordinates (side : Bool) : Option J → P
  | none => 1
  | some i => X (coordinateIndex side i)

private def lastSign : Option J → ℂ
  | none => -1
  | some _ => 1

private def signMatrix : Mat := Matrix.diagonal lastSign

private theorem signMatrix_mul_self : (signMatrix : Mat) * signMatrix = 1 := by
  rw [signMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  cases i <;> simp [lastSign]

private def rawMatrix (side : Bool) (X : Mat) : Mat :=
  if side then signMatrix * Xᵀ * signMatrix else -X

private theorem rawMatrix_add (side : Bool) (X Y : Mat) :
    rawMatrix side (X + Y) = rawMatrix side X + rawMatrix side Y := by
  cases side <;> simp [rawMatrix, Matrix.transpose_add, mul_add, add_mul, add_comm]

private theorem rawMatrix_smul (side : Bool) (c : ℂ) (X : Mat) :
    rawMatrix side (c • X) = c • rawMatrix side X := by
  cases side <;> simp [rawMatrix, Matrix.transpose_smul]

private theorem rawMatrix_lie (side : Bool) (X Y : Mat) :
    rawMatrix side ⁅X, Y⁆ = rawMatrix side Y * rawMatrix side X - rawMatrix side X * rawMatrix side Y := by
  cases side
  · simp [rawMatrix, Ring.lie_def]
  · have h (U V : Mat) :
        signMatrix * U * V * signMatrix = (signMatrix * U * signMatrix) *
          (signMatrix * V * signMatrix) := by
      symm
      calc
        _ = signMatrix * U * (signMatrix * signMatrix) * V * signMatrix := by
          simp only [mul_assoc]
        _ = _ := by rw [signMatrix_mul_self, mul_one]
    simp only [rawMatrix, ite_true, Ring.lie_def, Matrix.transpose_sub,
      Matrix.transpose_mul, mul_sub, sub_mul]
    rw [← mul_assoc signMatrix, ← mul_assoc signMatrix, h, h]

private def liftedMatrix (side : Bool) (X : Mat) :
    Matrix (Option J) (Option J) P :=
  (rawMatrix side X).map (C : ℂ →+* P)

private theorem liftedMatrix_lie (side : Bool) (X Y : Mat) :
    liftedMatrix side ⁅X, Y⁆ =
      liftedMatrix side Y * liftedMatrix side X - liftedMatrix side X * liftedMatrix side Y := by
  unfold liftedMatrix
  rw [rawMatrix_lie, ← Matrix.map_mul, ← Matrix.map_mul]
  apply Matrix.ext
  intro i j
  exact map_sub (C : ℂ →+* P) _ _

/-- The variation of the last homogeneous coordinate at its normalized value. -/
def normalizingCocycle (side : Bool) (X : Mat) : P :=
  (liftedMatrix side X *ᵥ normalizedCoordinates side) none

private def tangent (side : Bool) (X : Mat) : Option J → P :=
  liftedMatrix side X *ᵥ normalizedCoordinates side -
    normalizingCocycle side X • normalizedCoordinates side

/-- Infinitesimal change of the vector and covector projective coordinates. -/
def projectiveDerivation (X : Mat) : Derivation ℂ P P :=
  mkDerivation ℂ (Sum.elim (fun i => tangent false X (some i)) (fun i => tangent true X (some i)))

private theorem projectiveDerivation_coordinate (X : Mat) (side : Bool) (i : Option J) :
    projectiveDerivation X (normalizedCoordinates side i) = tangent side X i := by
  cases i with
  | none => simp [normalizedCoordinates, tangent, normalizingCocycle]
  | some i => cases side <;>
      simp [projectiveDerivation, normalizedCoordinates, coordinateIndex, mkDerivation_X]

omit [DecidableEq J] in
private theorem derivation_mulVec (D : Derivation ℂ P P) (M : Mat)
    (v : Option J → P) (i : Option J) :
    D ((M.map (C : ℂ →+* P) *ᵥ v) i) =
      (M.map (C : ℂ →+* P) *ᵥ fun j => D (v j)) i := by
  simp [Matrix.mulVec, dotProduct, map_sum, Derivation.leibniz]

private theorem projectiveDerivation_lifted (X Y : Mat) (side : Bool) (i : Option J) :
    projectiveDerivation X ((liftedMatrix side Y *ᵥ normalizedCoordinates side) i) =
      ((liftedMatrix side Y * liftedMatrix side X) *ᵥ normalizedCoordinates side) i -
        normalizingCocycle side X * (liftedMatrix side Y *ᵥ normalizedCoordinates side) i := by
  rw [liftedMatrix, derivation_mulVec]
  simp only [projectiveDerivation_coordinate]
  change ((liftedMatrix side Y) *ᵥ tangent side X) i = _
  rw [tangent, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_smul]
  rfl

theorem normalizingCocycle_lie (X Y : Mat) (side : Bool) :
    normalizingCocycle side ⁅X, Y⁆ =
      projectiveDerivation X (normalizingCocycle side Y) -
        projectiveDerivation Y (normalizingCocycle side X) := by
  conv_rhs => unfold normalizingCocycle
  rw [projectiveDerivation_lifted, projectiveDerivation_lifted]
  unfold normalizingCocycle
  rw [liftedMatrix_lie, Matrix.sub_mulVec, Pi.sub_apply]
  ring

private theorem projectiveDerivation_tangent (X Y : Mat) (side : Bool) (i : Option J) :
    projectiveDerivation X (tangent side Y i) - projectiveDerivation Y (tangent side X i) =
      tangent side ⁅X, Y⁆ i := by
  have h := normalizingCocycle_lie X Y side
  simp only [tangent, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, Derivation.leibniz,
    projectiveDerivation_lifted, projectiveDerivation_coordinate, liftedMatrix_lie, Matrix.sub_mulVec]
  rw [h]
  ring

theorem projectiveDerivation_lie (X Y : Mat) :
    projectiveDerivation ⁅X, Y⁆ = ⁅projectiveDerivation X, projectiveDerivation Y⁆ := by
  apply MvPolynomial.derivation_ext
  intro i
  rw [Derivation.commutator_apply]
  cases i with
  | inl i =>
    change projectiveDerivation ⁅X, Y⁆ (normalizedCoordinates false (some i)) =
      projectiveDerivation X (projectiveDerivation Y (normalizedCoordinates false (some i))) -
        projectiveDerivation Y (projectiveDerivation X (normalizedCoordinates false (some i)))
    rw [projectiveDerivation_coordinate, projectiveDerivation_coordinate,
      projectiveDerivation_coordinate, projectiveDerivation_tangent]
  | inr i =>
    change projectiveDerivation ⁅X, Y⁆ (normalizedCoordinates true (some i)) =
      projectiveDerivation X (projectiveDerivation Y (normalizedCoordinates true (some i))) -
        projectiveDerivation Y (projectiveDerivation X (normalizedCoordinates true (some i)))
    rw [projectiveDerivation_coordinate, projectiveDerivation_coordinate,
      projectiveDerivation_coordinate, projectiveDerivation_tangent]

private theorem liftedMatrix_add (side : Bool) (X Y : Mat) :
    liftedMatrix side (X + Y) = liftedMatrix side X + liftedMatrix side Y := by
  unfold liftedMatrix
  rw [rawMatrix_add]
  apply Matrix.ext
  intro i j
  exact map_add (C : ℂ →+* P) _ _

private theorem liftedMatrix_smul (side : Bool) (c : ℂ) (X : Mat) :
    liftedMatrix side (c • X) = c • liftedMatrix side X := by
  unfold liftedMatrix
  rw [rawMatrix_smul]
  apply Matrix.ext
  intro i j
  change C (c * rawMatrix side X i j) = c • (C (rawMatrix side X i j) : P)
  rw [Algebra.smul_def]
  exact map_mul (C : ℂ →+* P) c (rawMatrix side X i j)

private theorem normalizingCocycle_add (side : Bool) (X Y : Mat) :
    normalizingCocycle side (X + Y) = normalizingCocycle side X + normalizingCocycle side Y := by
  simp [normalizingCocycle, liftedMatrix_add, Matrix.add_mulVec]

private theorem normalizingCocycle_smul (side : Bool) (c : ℂ) (X : Mat) :
    normalizingCocycle side (c • X) = c • normalizingCocycle side X := by
  simp [normalizingCocycle, liftedMatrix_smul, Matrix.smul_mulVec]

private theorem tangent_add (side : Bool) (X Y : Mat) :
    tangent side (X + Y) = tangent side X + tangent side Y := by
  simp only [tangent, liftedMatrix_add, Matrix.add_mulVec, normalizingCocycle_add, add_smul]
  abel

private theorem tangent_smul (side : Bool) (c : ℂ) (X : Mat) :
    tangent side (c • X) = c • tangent side X := by
  simp only [tangent, liftedMatrix_smul, Matrix.smul_mulVec, normalizingCocycle_smul, smul_sub,
    smul_assoc]

/-- The zeroth-order term for the two normalization exponents. -/
def projectiveScalar (parameter : Bool → ℂ) (X : Mat) : P :=
  parameter false • normalizingCocycle false X + parameter true • normalizingCocycle true X

private theorem projectiveScalar_lie (parameter : Bool → ℂ) (X Y : Mat) :
    projectiveScalar parameter ⁅X, Y⁆ =
      projectiveDerivation X (projectiveScalar parameter Y) -
        projectiveDerivation Y (projectiveScalar parameter X) := by
  have h (D : Derivation ℂ P P) (c : ℂ) (p : P) : D (c • p) = c • D p :=
    D.toLinearMap.map_smul c p
  simp only [projectiveScalar, normalizingCocycle_lie, smul_sub, map_add, h]
  abel

private def projectiveEnd (parameter : Bool → ℂ) (X : Mat) : Module.End ℂ P :=
  (projectiveDerivation X).toLinearMap + LinearMap.mulLeft ℂ (projectiveScalar parameter X)

private theorem projectiveEnd_apply (parameter : Bool → ℂ) (X : Mat) (p : P) :
    projectiveEnd parameter X p =
      projectiveDerivation X p + projectiveScalar parameter X * p :=
  rfl

/-- The Lie action obtained by differentiating the vector and covector
coordinates and adding their two normalization exponents. -/
def projectiveLie (parameter : Bool → ℂ) : Mat →ₗ⁅ℂ⁆ Module.End ℂ P where
  toFun := projectiveEnd parameter
  map_add' X Y := by
    have h : projectiveDerivation (X + Y) = projectiveDerivation X + projectiveDerivation Y := by
      apply MvPolynomial.derivation_ext
      intro i
      cases i <;> simp [projectiveDerivation, mkDerivation_X, tangent_add]
    apply LinearMap.ext
    intro p
    simp only [LinearMap.add_apply, projectiveEnd_apply,
      projectiveScalar, h, Derivation.add_apply, normalizingCocycle_add, smul_add, add_mul]
    abel
  map_smul' c X := by
    have h : projectiveDerivation (c • X) = c • projectiveDerivation X := by
      apply MvPolynomial.derivation_ext
      intro i
      cases i <;> simp [projectiveDerivation, mkDerivation_X, tangent_smul]
    apply LinearMap.ext
    intro p
    change projectiveEnd parameter (c • X) p = c • projectiveEnd parameter X p
    simp only [projectiveEnd_apply, projectiveScalar, h, Derivation.smul_apply,
      normalizingCocycle_smul]
    simp only [Algebra.smul_def]
    ring
  map_lie' {X Y} := by
    apply LinearMap.ext
    intro p
    change projectiveEnd parameter ⁅X, Y⁆ p =
      projectiveEnd parameter X (projectiveEnd parameter Y p) -
        projectiveEnd parameter Y (projectiveEnd parameter X p)
    simp only [projectiveEnd_apply,
      projectiveDerivation_lie, Derivation.commutator_apply, projectiveScalar_lie,
      map_add, Derivation.leibniz]
    ring

theorem projectiveLie_apply (parameter : Bool → ℂ) (X : Mat) (p : P) :
    projectiveLie parameter X p =
      projectiveDerivation X p + projectiveScalar parameter X * p :=
  rfl

private def variableSide (i : A) : Bool := Sum.elim (fun _ => false) (fun _ => true) i

private def variableIndex (i : A) : J := Sum.elim id id i

/-- The off-diagonal matrix direction acting by the negative of a raising operator. -/
def raisingMatrix : A → Mat
  | Sum.inl i => Matrix.single none (some i) 1
  | Sum.inr i => Matrix.single (some i) none 1

private theorem liftedMatrix_raisingMatrix (side : Bool) (i : A) :
    liftedMatrix side (raisingMatrix i) =
      if side = variableSide i then Matrix.single none (some (variableIndex i)) (-1)
        else Matrix.single (some (variableIndex i)) none (-1) := by
  apply Matrix.ext
  intro j k
  cases side <;> cases i <;> cases j <;> cases k <;>
    simp [liftedMatrix, rawMatrix, raisingMatrix, variableSide, variableIndex, signMatrix,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply, lastSign] <;>
    split_ifs <;> simp_all [Matrix.diagonal_apply, lastSign]
  exact Ne.symm ‹_›

omit [DecidableEq J] in
private theorem sideEuler_X (i j : A) :
    sideEuler i (X j) = if variableSide i = variableSide j then X j else 0 := by
  classical
  let ev : Derivation ℂ P P →+ P :=
    { toFun := fun D => D (X j), map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ev (sideEuler i) = _
  rw [sideEuler, map_sum]
  change ∑ k ∈ Finset.univ.filter (fun k => variableSide k = variableSide i),
    (X k : P) * pderiv k (X j) = _
  by_cases h : variableSide i = variableSide j
  · rw [ite_eq_left h,
      Finset.sum_eq_single_of_mem j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩)]
    · rw [pderiv_X_self, mul_one]
    · intro k _ hne
      rw [pderiv_X_of_ne (Ne.symm hne), mul_zero]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro k hk
    have hne : k ≠ j := by
      rintro rfl
      exact h (Finset.mem_filter.mp hk).2.symm
    rw [pderiv_X_of_ne (Ne.symm hne), mul_zero]

private theorem normalizingCocycle_raisingMatrix (side : Bool) (i : A) :
    normalizingCocycle side (raisingMatrix i) = if side = variableSide i then -X i else 0 := by
  rw [normalizingCocycle, liftedMatrix_raisingMatrix]
  cases side <;> cases i <;>
    simp [variableSide, variableIndex, Matrix.single_mulVec, normalizedCoordinates, coordinateIndex]

private theorem projectiveDerivation_raisingMatrix (i : A) :
    projectiveDerivation (raisingMatrix i) = -(pderiv i.swap) + (X i : P) • sideEuler i := by
  apply MvPolynomial.derivation_ext
  intro j
  rw [Derivation.add_apply, Derivation.neg_apply, Derivation.smul_apply, sideEuler_X]
  have he (side : Bool) (j : J) :
      projectiveDerivation (raisingMatrix i) (X (coordinateIndex side j)) =
        tangent side (raisingMatrix i) (some j) :=
    projectiveDerivation_coordinate (raisingMatrix i) side (some j)
  have ht (side : Bool) (j : J) :
      tangent side (raisingMatrix i) (some j) =
        (liftedMatrix side (raisingMatrix i) *ᵥ normalizedCoordinates side) (some j) -
        normalizingCocycle side (raisingMatrix i) * X (coordinateIndex side j) := rfl
  cases j with
  | inl j =>
    change projectiveDerivation (raisingMatrix i) (X (coordinateIndex false j)) = _
    rw [he, ht, liftedMatrix_raisingMatrix, normalizingCocycle_raisingMatrix]
    cases i <;> simp [variableSide, variableIndex, normalizedCoordinates, coordinateIndex,
      Matrix.single_mulVec, pderiv_X, Pi.single_apply, smul_eq_mul, eq_comm,
      Function.update_apply, neg_ite]
  | inr j =>
    change projectiveDerivation (raisingMatrix i) (X (coordinateIndex true j)) = _
    rw [he, ht, liftedMatrix_raisingMatrix, normalizingCocycle_raisingMatrix]
    cases i <;> simp [variableSide, variableIndex, normalizedCoordinates, coordinateIndex,
      Matrix.single_mulVec, pderiv_X, Pi.single_apply, smul_eq_mul, eq_comm,
      Function.update_apply, neg_ite]

theorem projectiveLie_raisingMatrix (parameter : Bool → ℂ) (i : A) :
    projectiveLie parameter (raisingMatrix i) = -raising parameter i := by
  apply LinearMap.ext
  intro p
  rw [projectiveLie_apply, projectiveDerivation_raisingMatrix]
  change -(pderiv i.swap p) + (X i : P) * sideEuler i p +
    projectiveScalar parameter (raisingMatrix i) * p =
      -(pderiv i.swap p + (X i : P) * (parameter (variableSide i) • p - sideEuler i p))
  simp only [projectiveScalar, normalizingCocycle_raisingMatrix]
  cases i <;> simp [variableSide, Algebra.smul_def] <;> ring

theorem exists_projectiveLie_generators (parameter : Bool → ℂ) :
    ∃ B : Finset P, ∀ S : Submodule ℂ P, (∀ p ∈ B, p ∈ S) →
      (∀ X : Mat, ∀ p ∈ S, projectiveLie parameter X p ∈ S) → S = ⊤ := by
  obtain ⟨B, hB⟩ := exists_finite_raising_generators (J := J) parameter
  refine ⟨B, fun S hgen hstable => hB S hgen fun i p hp => ?_⟩
  have h := hstable (raisingMatrix i) p hp
  rw [projectiveLie_raisingMatrix, LinearMap.neg_apply] at h
  exact S.neg_mem_iff.mp h

/-- The point of a normalized projective vector at given affine coordinates. -/
def normalizedPoint (side : Bool) (x : A → ℂ) : Option J → ℂ
  | none => 1
  | some i => x (coordinateIndex side i)

/-- The normalized covector in the incidence relation has last coordinate `-1`. -/
def signedCovectorPoint (x : A → ℂ) : Option J → ℂ
  | none => -1
  | some i => x (Sum.inr i)

omit [Fintype J] [DecidableEq J] in
private theorem aeval_normalizedCoordinates (side : Bool) (x : A → ℂ) (i : Option J) :
    aeval x (normalizedCoordinates side i) = normalizedPoint side x i := by
  cases i <;> simp [normalizedCoordinates, normalizedPoint]

private theorem aeval_liftedMatrix_mulVec (side : Bool) (X : Mat) (x : A → ℂ) (i : Option J) :
    aeval x ((liftedMatrix side X *ᵥ normalizedCoordinates side) i) =
      (rawMatrix side X *ᵥ normalizedPoint side x) i := by
  simp only [liftedMatrix, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, aeval_C,
    Algebra.algebraMap_self_apply, aeval_normalizedCoordinates]

private theorem signMatrix_mulVec_normalizedPoint (x : A → ℂ) :
    (signMatrix : Mat) *ᵥ normalizedPoint true x = signedCovectorPoint x := by
  funext i
  cases i <;> simp [signMatrix, lastSign, Matrix.mulVec_diagonal, normalizedPoint,
    signedCovectorPoint, coordinateIndex]

private theorem rawMatrix_lineActions (X : Mat) (x : A → ℂ) (c e : ℂ)
    (hc : X *ᵥ normalizedPoint false x = c • normalizedPoint false x)
    (he : signedCovectorPoint x ᵥ* X = e • signedCovectorPoint x) (side : Bool) :
    rawMatrix side X *ᵥ normalizedPoint side x =
      (if side then e else -c) • normalizedPoint side x := by
  cases side
  · simp [rawMatrix, Matrix.neg_mulVec, hc, neg_smul]
  · have hs : (signMatrix : Mat) *ᵥ signedCovectorPoint x = normalizedPoint true x := by
      rw [← signMatrix_mulVec_normalizedPoint, Matrix.mulVec_mulVec, signMatrix_mul_self,
        Matrix.one_mulVec]
    have ht : Xᵀ *ᵥ signedCovectorPoint x = signedCovectorPoint x ᵥ* X := by
      funext i
      simp [Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
    simp only [rawMatrix, ite_true]
    rw [← Matrix.mulVec_mulVec, signMatrix_mulVec_normalizedPoint, ← Matrix.mulVec_mulVec,
      ht, he, Matrix.mulVec_smul, hs]

/-- Evaluation at a point of the projective coordinates intertwines any
matrix preserving its vector and covector lines with the scalar determined
by their two eigenvalues and the normalization exponents. -/
theorem aeval_projectiveLie_of_preserves_lines (parameter : Bool → ℂ) (X : Mat)
    (x : A → ℂ) (c e : ℂ)
    (hc : X *ᵥ normalizedPoint false x = c • normalizedPoint false x)
    (he : signedCovectorPoint x ᵥ* X = e • signedCovectorPoint x) (p : P) :
    aeval x (projectiveLie parameter X p) =
      (parameter true * e - parameter false * c) * aeval x p := by
  have hC (side : Bool) :
      aeval x (normalizingCocycle side X) = if side then e else -c := by
    rw [normalizingCocycle, aeval_liftedMatrix_mulVec, rawMatrix_lineActions X x c e hc he]
    simp [normalizedPoint]
  have hT (side : Bool) (i : Option J) : aeval x (tangent side X i) = 0 := by
    simp only [tangent, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, hC,
      aeval_liftedMatrix_mulVec, aeval_normalizedCoordinates,
      rawMatrix_lineActions X x c e hc he, sub_self]
  have hDerivX (i : A) : aeval x (projectiveDerivation X (MvPolynomial.X i)) = 0 := by
    cases i with
    | inl i =>
      change aeval x (projectiveDerivation X (normalizedCoordinates false (some i))) = 0
      rw [projectiveDerivation_coordinate, hT]
    | inr i =>
      change aeval x (projectiveDerivation X (normalizedCoordinates true (some i))) = 0
      rw [projectiveDerivation_coordinate, hT]
  have hDeriv (p : P) : aeval x (projectiveDerivation X p) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hDerivX, hp,
        mul_zero, add_zero]
  have hs (c : ℂ) (q : P) : aeval x (c • q) = c * aeval x q :=
    (aeval x).toLinearMap.map_smul c q
  rw [projectiveLie_apply, map_add, hDeriv, zero_add, map_mul]
  rw [projectiveScalar, map_add, hs, hs, hC false, hC true]
  change (parameter false * (-c) + parameter true * e) * aeval x p =
    (parameter true * e - parameter false * c) * aeval x p
  ring

/-- A matrix on the affine coordinates, extended by zero on the last coordinate. -/
def projectiveCompactBlock (X : Matrix J J ℂ) : Mat
  | some i, some j => X i j
  | _, _ => 0

/-- The coordinate derivatives of the positive-block matrix action. -/
def compactCoordinateChange (X : Matrix J J ℂ) : A → P
  | Sum.inl i => -∑ j, C (X i j) * MvPolynomial.X (Sum.inl j)
  | Sum.inr i => ∑ j, C (X j i) * MvPolynomial.X (Sum.inr j)

private theorem rawMatrix_projectiveCompactBlock (side : Bool) (X : Matrix J J ℂ) :
    rawMatrix side (projectiveCompactBlock X) =
      projectiveCompactBlock (if side then Xᵀ else -X) := by
  apply Matrix.ext
  intro i j
  cases side <;> cases i <;> cases j <;>
    simp [rawMatrix, projectiveCompactBlock, signMatrix, Matrix.diagonal_mul,
      Matrix.mul_diagonal, lastSign]

private theorem normalizingCocycle_projectiveCompactBlock (side : Bool) (X : Matrix J J ℂ) :
    normalizingCocycle side (projectiveCompactBlock X) = 0 := by
  simp [normalizingCocycle, liftedMatrix, rawMatrix_projectiveCompactBlock,
    Matrix.mulVec, dotProduct, projectiveCompactBlock]

/-- On the positive-block Lie subalgebra the projective action is the
derivation of the ordinary linear column and row coordinate actions. -/
theorem projectiveLie_compactBlock_apply (parameter : Bool → ℂ) (X : Matrix J J ℂ) (p : P) :
    projectiveLie parameter (projectiveCompactBlock X) p =
      mkDerivation ℂ (compactCoordinateChange X) p := by
  have he : projectiveDerivation (projectiveCompactBlock X) =
      mkDerivation ℂ (compactCoordinateChange X) := by
    apply MvPolynomial.derivation_ext
    intro i
    rw [mkDerivation_X]
    have h (s : Bool) (i : J) :
        projectiveDerivation (projectiveCompactBlock X) (MvPolynomial.X (coordinateIndex s i)) =
          (liftedMatrix s (projectiveCompactBlock X) *ᵥ normalizedCoordinates s) (some i) := by
      change projectiveDerivation _ (normalizedCoordinates s (some i)) = _
      rw [projectiveDerivation_coordinate]
      simp [tangent, normalizingCocycle_projectiveCompactBlock]
    cases i with
    | inl i =>
      change projectiveDerivation _ (MvPolynomial.X (coordinateIndex false i)) = _
      rw [h]
      simp [liftedMatrix, rawMatrix_projectiveCompactBlock, Matrix.mulVec, dotProduct,
        Fintype.sum_option, projectiveCompactBlock, normalizedCoordinates, coordinateIndex,
        compactCoordinateChange, ← Finset.sum_neg_distrib]
    | inr i =>
      change projectiveDerivation _ (MvPolynomial.X (coordinateIndex true i)) = _
      rw [h]
      simp [liftedMatrix, rawMatrix_projectiveCompactBlock, Matrix.mulVec, dotProduct,
        Fintype.sum_option, projectiveCompactBlock, normalizedCoordinates, coordinateIndex,
        compactCoordinateChange]
  rw [projectiveLie_apply, he]
  simp [projectiveScalar, normalizingCocycle_projectiveCompactBlock]

end Langlands.Archimedean.RankOneQuadric
