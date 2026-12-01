import Langlands.BaseChange.FiniteAlgebraAnalyticNorm
import Langlands.BaseChange.GeneralLinearAdjointLowerMinor
import Langlands.BaseChange.TwistedTriangularDifferential
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Ring.Units

/-! # Square charts for the triangular multiplication and conjugation map -/

noncomputable section

namespace Langlands.BaseChange

open Matrix ContinuousLinearMap
open scoped Classical RightActions

universe u

private abbrev Position (n : ℕ) := Fin n × Fin n

/-- Matrix entries on and above the diagonal. -/
abbrev UpperMatrixEntry (n : ℕ) := { i : Position n // ¬ i.2 < i.1 }

/-- The conjugator coordinates not selected for the lower minor. -/
abbrev TriangularConjugationComplement {n : ℕ} (e : LowerMatrixEntry n ↪ Position n) :=
  { i : Position n // i ∉ Set.range e }

/-- Source and target coordinates for a square extension of the triangular product map. -/
abbrev TriangularConjugationIndex {n : ℕ} (e : LowerMatrixEntry n ↪ Position n) :=
  UpperMatrixEntry n ⊕ (LowerMatrixEntry n ⊕ TriangularConjugationComplement e)

variable {F : Type u} {n : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) F
local notation "Tri" => upperTriangularSubalgebra F F n
local notation "G" => GeneralLinear n F

section Field

variable [Field F]

/-- Upper triangular matrices in their independent entry coordinates. -/
def upperMatrixEntryLinearEquiv (F : Type u) [Field F] (n : ℕ) :
    upperTriangularSubalgebra F F n ≃ₗ[F] (UpperMatrixEntry n → F) where
  toFun X i := X.val i.val.1 i.val.2
  invFun z := ⟨Matrix.of fun i j => if h : j < i then 0 else z ⟨(i, j), h⟩,
    fun _ _ h => dite_eq_left h⟩
  left_inv X := by
    apply Subtype.ext
    ext i j
    change (if h : j < i then 0 else X.val i j) = X.val i j
    split_ifs with h
    · exact (X.property h).symm
    · rfl
  right_inv z := by
    funext i
    exact dite_eq_right i.property
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem upperMatrixEntryLinearEquiv_apply (X : Tri) (i : UpperMatrixEntry n) :
    upperMatrixEntryLinearEquiv F n X i = X.val i.val.1 i.val.2 := rfl

@[simp]
theorem upperMatrixEntryLinearEquiv_symm_apply (x : UpperMatrixEntry n → F) (i j : Fin n) :
    ((upperMatrixEntryLinearEquiv F n).symm x).val i j =
      if h : j < i then 0 else x ⟨(i, j), h⟩ := rfl

private def matrixEntryLinearEquiv : Mat ≃ₗ[F] (Position n → F) where
  toFun X i := X i.1 i.2
  invFun z := Matrix.of fun i j => z (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Enumerate the conjugator entries with the selected columns first. -/
def triangularConjugationColumnEquiv (e : LowerMatrixEntry n ↪ Position n) :
    LowerMatrixEntry n ⊕ TriangularConjugationComplement e ≃ Position n :=
  ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range e))

@[simp]
theorem triangularConjugationColumnEquiv_inl (e : LowerMatrixEntry n ↪ Position n)
    (i : LowerMatrixEntry n) : triangularConjugationColumnEquiv e (Sum.inl i) = e i := rfl

@[simp]
theorem triangularConjugationColumnEquiv_inr (e : LowerMatrixEntry n ↪ Position n)
    (i : TriangularConjugationComplement e) :
    triangularConjugationColumnEquiv e (Sum.inr i) = i.val := rfl

variable (e : LowerMatrixEntry n ↪ Position n)

/-- Read an upper triangular matrix and a conjugator from the source coordinates. -/
def triangularConjugationInput : (TriangularConjugationIndex e → F) ≃ₗ[F] Tri × Mat :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ F F).trans
    ((upperMatrixEntryLinearEquiv F n).symm.prodCongr
      ((LinearEquiv.piCongrLeft' F (fun _ => F) (triangularConjugationColumnEquiv e)).trans
        matrixEntryLinearEquiv.symm))

@[simp]
theorem triangularConjugationInput_fst (z : TriangularConjugationIndex e → F)
    (i j : Fin n) : (triangularConjugationInput e z).1.val i j =
      if h : j < i then 0 else z (Sum.inl ⟨(i, j), h⟩) := rfl

@[simp]
theorem triangularConjugationInput_snd (z : TriangularConjugationIndex e → F)
    (i j : Fin n) : (triangularConjugationInput e z).2 i j =
      z (Sum.inr ((triangularConjugationColumnEquiv e).symm (i, j))) := rfl

private def triangularConjugationRowEquiv (n : ℕ) :
    UpperMatrixEntry n ⊕ LowerMatrixEntry n ≃ Position n :=
  (Equiv.sumComm _ _).trans (Equiv.sumCompl fun p : Position n => p.2 < p.1)

/-- Write the image matrix and retained conjugator entries in target coordinates. -/
def triangularConjugationOutput : (Mat × (TriangularConjugationComplement e → F)) ≃ₗ[F]
    (TriangularConjugationIndex e → F) :=
  (((matrixEntryLinearEquiv (F := F) (n := n)).trans
    (LinearEquiv.piCongrLeft' F (fun _ => F) (triangularConjugationRowEquiv n).symm)).prodCongr
      (LinearEquiv.refl F (TriangularConjugationComplement e → F))).trans
    ((LinearEquiv.sumArrowLequivProdArrow _ _ F F).symm.trans
      (LinearEquiv.piCongrLeft' F (fun _ => F) (Equiv.sumAssoc _ _ _)))

@[simp]
theorem triangularConjugationOutput_upper (X : Mat) (r : TriangularConjugationComplement e → F)
    (i : UpperMatrixEntry n) : triangularConjugationOutput e (X, r) (Sum.inl i) =
      X i.val.1 i.val.2 := by
  simp [triangularConjugationOutput, triangularConjugationRowEquiv, matrixEntryLinearEquiv,
    LinearEquiv.piCongrLeft'_apply]
  rfl

@[simp]
theorem triangularConjugationOutput_lower (X : Mat) (r : TriangularConjugationComplement e → F)
    (i : LowerMatrixEntry n) : triangularConjugationOutput e (X, r) (Sum.inr (Sum.inl i)) =
      X i.val.1 i.val.2 := by
  simp [triangularConjugationOutput, triangularConjugationRowEquiv, matrixEntryLinearEquiv,
    LinearEquiv.piCongrLeft'_apply]
  rfl

@[simp]
theorem triangularConjugationOutput_complement (X : Mat)
    (r : TriangularConjugationComplement e → F) (i : TriangularConjugationComplement e) :
    triangularConjugationOutput e (X, r) (Sum.inr (Sum.inr i)) = r i := rfl

private def inputUpper : (TriangularConjugationIndex e → F) →ₗ[F] Mat :=
  (upperTriangularSubalgebra F F n).val.toLinearMap.comp <|
    (LinearMap.fst F Tri Mat).comp (triangularConjugationInput e).toLinearMap

private def inputConjugator : (TriangularConjugationIndex e → F) →ₗ[F] Mat :=
  (LinearMap.snd F Tri Mat).comp (triangularConjugationInput e).toLinearMap

private def inputComplement : (TriangularConjugationIndex e → F) →ₗ[F]
    (TriangularConjugationComplement e → F) where
  toFun x i := x (Sum.inr (Sum.inr i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem inputComplement_eq (z : TriangularConjugationIndex e → F)
    (i : TriangularConjugationComplement e) :
    inputComplement e z i = inputConjugator e z i.val.1 i.val.2 := by
  have h := (triangularConjugationColumnEquiv e).symm_apply_eq.mpr
    (triangularConjugationColumnEquiv_inr e i).symm
  exact (congrArg (fun j => z (Sum.inr j)) h).symm

/-- The square chart sends the coordinates of `(p,k)` to those of `p k⁻¹ t k`
together with all the unselected entries of `k`. -/
def triangularConjugationChart (t : G) (z : TriangularConjugationIndex e → F) :
    TriangularConjugationIndex e → F :=
  triangularConjugationOutput e
    (inputUpper e z * (Ring.inverse (inputConjugator e z) * t.val * inputConjugator e z),
      inputComplement e z)

/-- The source point in the square chart associated with two invertible factors. -/
def triangularConjugationChartPoint (p : GeneralLinear.upperTriangularSubgroup n F) (k : G) :
    TriangularConjugationIndex e → F :=
  (triangularConjugationInput e).symm (⟨p.val.val, p.property⟩, k.val)

@[simp]
theorem triangularConjugationChart_at_point (t k : G)
    (p : GeneralLinear.upperTriangularSubgroup n F) :
    triangularConjugationChart e t (triangularConjugationChartPoint e p k) =
      triangularConjugationOutput e ((p.val * (k⁻¹ * t * k)).val,
        fun i => k.val i.val.1 i.val.2) := by
  have hp : inputUpper e (triangularConjugationChartPoint e p k) = p.val.val := by
    simp [inputUpper, triangularConjugationChartPoint]
  have hk : inputConjugator e (triangularConjugationChartPoint e p k) = k.val := by
    simp [inputConjugator, triangularConjugationChartPoint]
  rw [triangularConjugationChart, hp, hk, Ring.inverse_unit]
  congr 1
  apply Prod.ext
  · rfl
  · funext i
    exact (inputComplement_eq e _ i).trans (congrArg (fun X : Mat => X i.val.1 i.val.2) hk)

/-- In raw coordinates the differential has matrix component
`Y A + p (A (k⁻¹ X) − (k⁻¹ X) A)`, where `A = k⁻¹ t k`. -/
def triangularConjugationChartDifferential (t p k : G) :
    Module.End F (TriangularConjugationIndex e → F) :=
  let a := (k⁻¹ * t * k).val
  let d₁ := (LinearMap.mulRight F a).comp (inputUpper e)
  let d₂ := (LinearMap.mulLeft F p.val).comp <|
    (LinearMap.mulLeft F a - LinearMap.mulRight F a).comp <|
      (LinearMap.mulLeft F k⁻¹.val).comp (inputConjugator e)
  (triangularConjugationOutput e).toLinearMap.comp ((d₁ + d₂).prod (inputComplement e))

theorem triangularConjugationChartDifferential_apply (t p k : G)
    (z : TriangularConjugationIndex e → F) :
    let a := (k⁻¹ * t * k).val
    let y := (triangularConjugationInput e z).1.val
    let x := k⁻¹.val * (triangularConjugationInput e z).2
    triangularConjugationChartDifferential e t p k z =
      triangularConjugationOutput e (y * a + p.val * (a * x - x * a),
        fun i => z (Sum.inr (Sum.inr i))) := rfl

end Field

section NormedField

variable [NontriviallyNormedField F] [CompleteSpace F]
variable (e : LowerMatrixEntry n ↪ Position n)

omit [CompleteSpace F] in
private theorem hasStrictFDerivAt_triangularProduct
    {R E : Type*} [NormedRing R] [NormedAlgebra F R] [CompleteSpace R]
    [NormedAddCommGroup E] [NormedSpace F E] (P K : E →L[F] R) (p t k : Rˣ)
    (a : E) (hp : P a = p.val) (hk : K a = k.val) :
    ∃ d : E →L[F] R,
      HasStrictFDerivAt (fun z => P z * (Ring.inverse (K z) * t.val * K z)) d a ∧
      ∀ z, d z = P z * (k⁻¹ * t * k).val +
        p.val * ((k⁻¹ * t * k).val * (k⁻¹.val * K z) -
          (k⁻¹.val * K z) * (k⁻¹ * t * k).val) := by
  have hinv : HasStrictFDerivAt Ring.inverse (-mulLeftRight F R k⁻¹.val k⁻¹.val) (K a) :=
    hk.symm ▸ hasStrictFDerivAt_ringInverse (𝕜 := F) k
  have hprod := (P.hasStrictFDerivAt (x := a)).mul'
    (((hinv.comp a K.hasStrictFDerivAt).mul_const' t.val).mul' K.hasStrictFDerivAt)
  refine ⟨_, hprod, ?_⟩
  intro z
  have hcancel (x : R) : k.val * (k⁻¹.val * x) = x := by
    rw [← mul_assoc, Units.mul_inv, one_mul]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    _root_.neg_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    mulLeftRight_apply, Pi.mul_apply, hp, hk, Ring.inverse_unit, Units.val_mul, mul_assoc, hcancel]
  noncomm_ring

/-- Strict differentiation of the square chart at invertible triangular and conjugator
coordinates. The coordinates retained in the output differentiate to themselves. -/
theorem hasStrictFDerivAt_triangularConjugationChart (t k : G)
    (p : GeneralLinear.upperTriangularSubgroup n F) :
    HasStrictFDerivAt (triangularConjugationChart e t)
      (LinearMap.toContinuousLinearMap (triangularConjugationChartDifferential e t p.val k))
      (triangularConjugationChartPoint e p k) := by
  let : IsModuleTopology F Mat := inferInstanceAs (IsModuleTopology F (Fin n → Fin n → F))
  let : NormedRing Mat := finiteAlgebraNormedRing F Mat
  let : NormedAlgebra F Mat := finiteAlgebraNormedAlgebra F Mat
  let : UniformSpace Mat := PseudoMetricSpace.toUniformSpace
  let : CompleteSpace Mat := FiniteDimensional.complete F Mat
  let a := triangularConjugationChartPoint e p k
  let P := (inputUpper (F := F) e).toContinuousLinearMap
  let K := (inputConjugator (F := F) e).toContinuousLinearMap
  have hp : P a = p.val.val := by simp [P, a, inputUpper, triangularConjugationChartPoint]
  have hk : K a = k.val := by simp [K, a, inputConjugator, triangularConjugationChartPoint]
  obtain ⟨D, hprod, hD⟩ := hasStrictFDerivAt_triangularProduct P K p.val t k a hp hk
  let R := (inputComplement (F := F) e).toContinuousLinearMap
  let O := (triangularConjugationOutput (F := F) e).toLinearMap.toContinuousLinearMap
  have h := O.hasStrictFDerivAt.comp a (hprod.prodMk (R.hasStrictFDerivAt (x := a)))
  change HasStrictFDerivAt (triangularConjugationChart e t) _ a at h
  have hmap : O.comp (D.prod R) =
      LinearMap.toContinuousLinearMap (triangularConjugationChartDifferential e t p.val k) := by
    apply ContinuousLinearMap.ext
    intro z
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hD]
    rfl
  rwa [hmap] at h

end NormedField

/-- The square extension has the stated strict differential at every invertible
upper triangular factor and conjugator. -/
def GeneralLinearTriangularConjugationChartStatement.{v} : Prop :=
  ∀ (F : Type v) [NontriviallyNormedField F] [CompleteSpace F] (n : ℕ)
    (e : LowerMatrixEntry n ↪ Fin n × Fin n) (t k : GeneralLinear n F)
    (p : GeneralLinear.upperTriangularSubgroup n F),
    HasStrictFDerivAt (triangularConjugationChart e t)
      (LinearMap.toContinuousLinearMap (triangularConjugationChartDifferential e t p.val k))
      (triangularConjugationChartPoint e p k)

theorem generalLinearTriangularConjugationChart :
    GeneralLinearTriangularConjugationChartStatement.{u} :=
  fun _ _ _ _ e t k p => hasStrictFDerivAt_triangularConjugationChart e t k p

end Langlands.BaseChange
