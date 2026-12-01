import Langlands.AlgebraicGeometry.NonsingularPolynomialSystemBound
import Langlands.BaseChange.GeneralLinearTriangularConjugationChart
import Langlands.RingTheory.LocalFieldDensity.ImplicitPoints

/-! # Uniform fiber bounds for square triangular conjugation charts -/

noncomputable section

open Filter Matrix MvPolynomial
open scoped Classical ENat Topology

namespace Langlands.BaseChange

open Langlands.AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointManifold (polynomialDerivative polynomialDerivative_apply)
open Langlands.RingTheory.LocalFieldDensity (hasStrictFDerivAt_polynomial_eval)

universe u

variable {F : Type u} {n : ℕ} (e : LowerMatrixEntry n ↪ Fin n × Fin n)

local notation "ι" => TriangularConjugationIndex e
local notation "E" => (ι → F)
local notation "Mat" => Matrix (Fin n) (Fin n) F
local notation "G" => GeneralLinear n F

private def upperCoordinates {R : Type*} [Zero R] (z : ι → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if h : j < i then 0 else z (Sum.inl ⟨(i, j), h⟩)

private def conjugatorCoordinates {R : Type*} (z : ι → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => z (Sum.inr ((triangularConjugationColumnEquiv e).symm (i, j)))

private theorem map_upperCoordinates {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (z : ι → R) :
    f.mapMatrix (upperCoordinates e z) = upperCoordinates e (f ∘ z) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, upperCoordinates, Matrix.of_apply]
  split <;> simp

private theorem map_conjugatorCoordinates {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (z : ι → R) :
    f.mapMatrix (conjugatorCoordinates e z) = conjugatorCoordinates e (f ∘ z) := rfl

private def clearedEquations {R : Type*} [CommRing R]
    (t : Matrix (Fin n) (Fin n) R) (y z : ι → R) : ι → R :=
  let k := conjugatorCoordinates e z
  let a := upperCoordinates e z * (k.adjugate * t * k)
  fun j =>
    (match j with
    | Sum.inl i => a i.val.1 i.val.2
    | Sum.inr (Sum.inl i) => a i.val.1 i.val.2
    | Sum.inr (Sum.inr _) => k.det * z j) - k.det * y j

private theorem map_clearedEquations {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (t : Matrix (Fin n) (Fin n) R) (y z : ι → R) (j : ι) :
    f (clearedEquations e t y z j) = clearedEquations e (f.mapMatrix t) (f ∘ y) (f ∘ z) j := by
  have hdet := (f.map_det (conjugatorCoordinates e z)).trans
    (congrArg Matrix.det (map_conjugatorCoordinates e f z))
  let a := upperCoordinates e z *
    ((conjugatorCoordinates e z).adjugate * t * conjugatorCoordinates e z)
  let a' := upperCoordinates e (f ∘ z) *
    ((conjugatorCoordinates e (f ∘ z)).adjugate * f.mapMatrix t * conjugatorCoordinates e (f ∘ z))
  have hprod : f.mapMatrix a = a' := by
    change f.mapMatrix (_ * (_ * _ * _)) = _
    simp only [map_mul, f.map_adjugate, map_upperCoordinates, map_conjugatorCoordinates]
    rfl
  have hentry (i j : Fin n) : f (a i j) = a' i j :=
    congrArg (fun A : Matrix (Fin n) (Fin n) S => A i j) hprod
  rcases j with i | i | i
  · simp only [clearedEquations, map_sub, map_mul, hdet, Function.comp_apply]
    exact congrArg (· - _) (hentry i.val.1 i.val.2)
  · simp only [clearedEquations, map_sub, map_mul, hdet, Function.comp_apply]
    exact congrArg (· - _) (hentry i.val.1 i.val.2)
  · simp [clearedEquations, hdet]

section Field

variable [Field F]

private abbrev Parameter := (Fin n × Fin n) ⊕ ι

private def universalEquations : ι → MvPolynomial ι (MvPolynomial (Parameter e) F) :=
  clearedEquations e
    (Matrix.of fun i j => C (X (Sum.inl (i, j)))) (fun j => C (X (Sum.inr j))) X

private def specializeParameters (t : Mat) (y : E) : MvPolynomial (Parameter e) F →+* F :=
  eval (Sum.elim (fun i => t i.1 i.2) y)

private theorem eval_universalEquations (t : Mat) (y z : E) (j : ι) :
    eval z (MvPolynomial.map (specializeParameters e t y) (universalEquations (F := F) e j)) =
      clearedEquations e t y z j := by
  rw [← eval₂_eq_eval_map]
  change eval₂Hom (specializeParameters e t y) z (universalEquations e j) = _
  rw [universalEquations, map_clearedEquations]
  congr 1
  · ext i j
    simp [specializeParameters]
  · funext i
    simp [specializeParameters]
  · funext i
    simp

private theorem clearedEquations_eq_smul_chart (t : G) (y z : E)
    (hz : (conjugatorCoordinates e z).det ≠ 0) :
    clearedEquations e t.val y z = (conjugatorCoordinates e z).det •
      (triangularConjugationChart e t z - y) := by
  let k := Matrix.GeneralLinearGroup.mkOfDetNeZero (conjugatorCoordinates e z) hz
  have hadj : (conjugatorCoordinates e z).adjugate =
      (conjugatorCoordinates e z).det • Ring.inverse (conjugatorCoordinates e z) := by
    change k.val.adjugate = k.val.det • Ring.inverse k.val
    calc
      k.val.adjugate = (k.val.adjugate * k.val) * k⁻¹.val := by
        rw [mul_assoc, Units.mul_inv, mul_one]
      _ = _ := by
        rw [Matrix.adjugate_mul, Matrix.smul_mul, one_mul, Ring.inverse_unit]
  have hform : triangularConjugationChart e t z = triangularConjugationOutput e
      (upperCoordinates e z *
        (Ring.inverse (conjugatorCoordinates e z) * t.val * conjugatorCoordinates e z),
        fun i => z (Sum.inr (Sum.inr i))) := rfl
  funext j
  rcases j with i | i | i
  · simp [clearedEquations, hform, hadj, mul_sub]
  · simp [clearedEquations, hform, hadj, mul_sub]
  · simp [clearedEquations, hform, mul_sub]

private theorem chartPoint_det (p : GeneralLinear.upperTriangularSubgroup n F) (k : G) :
    (conjugatorCoordinates e (triangularConjugationChartPoint e p k)).det ≠ 0 := by
  have h : conjugatorCoordinates e (triangularConjugationChartPoint e p k) = k.val := by
    apply Matrix.ext
    intro i j
    have h := triangularConjugationInput_snd e (triangularConjugationChartPoint e p k) i j
    rw [triangularConjugationChartPoint, LinearEquiv.apply_symm_apply] at h
    exact h.symm
  rw [h]
  exact ((Matrix.isUnit_iff_isUnit_det k.val).mp k.isUnit).ne_zero

end Field

variable [NontriviallyNormedField F] [CompleteSpace F]

private theorem nonsingular_clearedEquations (t k : G)
    (p : GeneralLinear.upperTriangularSubgroup n F) (y : E)
    (hy : triangularConjugationChart e t (triangularConjugationChartPoint e p k) = y)
    (hjac : LinearMap.det (triangularConjugationChartDifferential e t p.val k) ≠ 0) :
    let ρ := specializeParameters e t.val y
    let x := triangularConjugationChartPoint e p k
    (∀ j, eval₂Hom ρ x (universalEquations e j) = 0) ∧
      (Matrix.of fun i j => eval₂Hom ρ x (pderiv i (universalEquations e j))).det ≠ 0 := by
  classical
  dsimp only
  let ρ := specializeParameters e t.val y
  let x := triangularConjugationChartPoint e p k
  let q := fun j => MvPolynomial.map ρ (universalEquations e j)
  have hx : (conjugatorCoordinates e x).det ≠ 0 := chartPoint_det e p k
  have heq (z : E) (hz : (conjugatorCoordinates e z).det ≠ 0) :
      (fun j => eval z (q j)) = (conjugatorCoordinates e z).det •
        (triangularConjugationChart e t z - y) := by
    funext j
    rw [eval_universalEquations, clearedEquations_eq_smul_chart e t y z hz]
  refine ⟨fun j => ?_, ?_⟩
  · change eval₂ ρ x (universalEquations e j) = 0
    rw [eval₂_eq_eval_map]
    have hzero : (fun j => eval x (q j)) = 0 := by
      rw [heq x hx, show triangularConjugationChart e t x = y from hy, sub_self, smul_zero]
    exact congrFun hzero j
  let detPoly : MvPolynomial ι F := (conjugatorCoordinates e X).det
  have hdet (z : E) : eval z detPoly = (conjugatorCoordinates e z).det := by
    change eval z (conjugatorCoordinates e X).det = _
    rw [RingHom.map_det, map_conjugatorCoordinates]
    simp [Function.comp_def]
  have hd := hasStrictFDerivAt_polynomial_eval detPoly x
  simp_rw [hdet] at hd
  let D := LinearMap.toContinuousLinearMap (triangularConjugationChartDifferential e t p.val k)
  have hchart : HasStrictFDerivAt (triangularConjugationChart e t) D x :=
    hasStrictFDerivAt_triangularConjugationChart e t k p
  have hprod := hd.smul (hchart.sub_const y)
  have hfun : (fun z => (conjugatorCoordinates e z).det •
        (triangularConjugationChart e t z - y)) =ᶠ[𝓝 x] fun z j => eval z (q j) := by
    filter_upwards [hd.continuousAt.eventually_ne hx] with z hz using (heq z hz).symm
  have hpoly : HasStrictFDerivAt (fun z j => eval z (q j))
      ((conjugatorCoordinates e x).det • D) x := by
    simpa [hy, x] using hprod.congr_of_eventuallyEq hfun
  let L := ContinuousLinearMap.pi fun j => polynomialDerivative (q j) x
  have hL : HasStrictFDerivAt (fun z j => eval z (q j)) L x := by
    rw [hasStrictFDerivAt_pi']
    exact fun j => hasStrictFDerivAt_polynomial_eval (q j) x
  have huniq : L = (conjugatorCoordinates e x).det • D :=
    hL.hasFDerivAt.unique hpoly.hasFDerivAt
  have hdetL : LinearMap.det L.toLinearMap ≠ 0 := by
    rw [huniq]
    change LinearMap.det ((conjugatorCoordinates e x).det •
      triangularConjugationChartDifferential e t p.val k) ≠ 0
    rw [LinearMap.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hx) hjac
  have hmatrix :
      Matrix.of (fun i j => eval₂Hom ρ x (pderiv i (universalEquations e j))) =
        (LinearMap.toMatrix' L.toLinearMap).transpose := by
    ext i j
    change eval₂ ρ x (pderiv i (universalEquations e j)) =
      LinearMap.toMatrix' L.toLinearMap j i
    rw [LinearMap.toMatrix'_apply, eval₂_eq_eval_map, ← pderiv_map]
    change eval x (pderiv i (q j)) = polynomialDerivative (q j) x (Pi.single i 1)
    rw [polynomialDerivative_apply]
    simp [Pi.single_apply, Finset.sum_ite_eq']
  change (Matrix.of fun i j => eval₂Hom ρ x (pderiv i (universalEquations e j))).det ≠ 0
  rwa [hmatrix, Matrix.det_transpose, LinearMap.det_toMatrix']

/-- Invertible upper triangular and conjugator coordinates where the chart differential
is nonsingular. -/
def triangularConjugationNonsingularDomain (t : G) : Set E :=
  {z | ∃ (p : GeneralLinear.upperTriangularSubgroup n F) (k : G),
    z = triangularConjugationChartPoint e p k ∧
      LinearMap.det (triangularConjugationChartDifferential e t p.val k) ≠ 0}

/-- The nonsingular part of each square chart has fibers bounded uniformly in
the torus and target entries. -/
theorem exists_card_triangularConjugation_nonsingular_fiber_le :
    ∃ b : ℕ, ∀ (t : G) (y : E),
      ENat.card {z : triangularConjugationNonsingularDomain e t //
        triangularConjugationChart e t z.val = y} ≤ (b : ℕ∞) := by
  classical
  obtain ⟨b, hb⟩ := exists_card_nonsingularPolynomialSolution_le (universalEquations (F := F) e)
  refine ⟨b, fun t y => ?_⟩
  let ρ := specializeParameters e t.val y
  let : Algebra (MvPolynomial (Parameter e) F) F := ρ.toAlgebra
  let sol : {z : triangularConjugationNonsingularDomain e t //
      triangularConjugationChart e t z.val = y} →
      NonsingularPolynomialSolution (universalEquations (F := F) e) F := fun z =>
    ⟨z.val.val, by
      obtain ⟨p, k, hk, hjac⟩ := z.val.property
      have hy := z.property
      change z.val.val = triangularConjugationChartPoint e p k at hk
      rw [hk] at hy ⊢
      exact nonsingular_clearedEquations e t k p y hy hjac⟩
  have hinj : Function.Injective sol := by
    intro a b h
    have hval := congrArg (fun s : NonsingularPolynomialSolution (universalEquations e) F => s.val) h
    exact Subtype.ext (Subtype.ext hval)
  exact (ENat.card_le_card_of_injective hinj).trans (hb F)

/-- Square triangular conjugation charts have uniformly bounded nonsingular fibers. -/
def GeneralLinearTriangularConjugationFibersStatement.{v} : Prop :=
  ∀ (F : Type v) [NontriviallyNormedField F] [CompleteSpace F] (n : ℕ)
    (e : LowerMatrixEntry n ↪ Fin n × Fin n), ∃ b : ℕ,
      ∀ (t : GeneralLinear n F) (y : TriangularConjugationIndex e → F),
        ENat.card {z : triangularConjugationNonsingularDomain e t //
          triangularConjugationChart e t z.val = y} ≤ (b : ℕ∞)

theorem generalLinearTriangularConjugationFibers :
    GeneralLinearTriangularConjugationFibersStatement.{u} := by
  intro F _ _ n e
  exact exists_card_triangularConjugation_nonsingular_fiber_le (F := F) e

end Langlands.BaseChange
