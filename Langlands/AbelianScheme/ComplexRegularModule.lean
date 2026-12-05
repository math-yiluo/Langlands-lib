import Langlands.AbelianScheme.ComplexPeriodModules
import Langlands.AbelianScheme.ComplexRealPeriods

/-! # The right complex structure on a regular rational period module -/

noncomputable section

open CategoryTheory
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme.ComplexExponentialSystem

variable (u : ComplexExponentialSystem) {X : AbelianScheme ComplexBase}
  {D : Type} [Ring D] [Algebra ℚ D] (i : D →ₐ[ℚ] Rationalization.End X)

set_option quotPrecheck false in
local notation "V" => (Fin (u.obj X).dimension → ℂ)
set_option quotPrecheck false in
local notation "QH" => (ℚ ⊗[ℤ] (u.obj X).periodLattice)
local notation "B" => (ℝ ⊗[ℚ] D)

/-- The actual Lie coordinates of a real vector in a regular rational
period module, using the given rational module identification. -/
def realRegularPeriodEquiv :
    letI := u.periodModule i
    (D ≃ₗ[D] QH) → (B ≃ₗ[ℝ] V) := by
  letI := u.periodModule i
  letI := u.periodModule_isScalarTower i
  exact fun e => (LinearEquiv.baseChange ℚ ℝ D QH (e.restrictScalars ℚ)).trans (u.obj X).realPeriodEquiv

/-- Rational module isomorphisms of the regular module with the rational
period module for the action of `D` through the original endomorphisms. -/
abbrev RegularPeriodFrame : Type := letI := u.periodModule i; D ≃ₗ[D] QH

variable (f : u.RegularPeriodFrame i)

/-- The real realization on elementary tensors. -/
@[simp] theorem realRegularPeriodEquiv_tmul (r : ℝ) (a : D) :
    u.realRegularPeriodEquiv i f (r ⊗ₜ[ℚ] a) = r • u.rationalPeriodInclusion X (f a) := by
  letI := u.periodModule i
  letI := u.periodModule_isScalarTower i
  change (u.obj X).realPeriodEquiv ((LinearEquiv.baseChange ℚ ℝ D QH (f.restrictScalars ℚ)) (r ⊗ₜ[ℚ] a)) = _
  rw [LinearEquiv.baseChange_tmul, realPeriodEquiv_tmul]
  rfl

/-- The rational left action in the regular module is the actual
complex differential of the original rational endomorphism. -/
theorem realRegularPeriodEquiv_left (a : D) (x : B) :
    u.realRegularPeriodEquiv i f (((1 : ℝ) ⊗ₜ[ℚ] a) * x) =
      u.rationalCoordinateDifferential (i a).asHom (u.realRegularPeriodEquiv i f x) := by
  letI := u.periodModule i
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  | tmul r b =>
    have he : f (a * b) = u.rationalPeriodMap (i a).asHom (f b) := f.map_smul a b
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, realRegularPeriodEquiv_tmul, he]
    rw [LinearMap.map_smul_of_tower, rationalCoordinateDifferential_period]

theorem complexScalar_left (z : ℂ) (a x : B) :
    (u.realRegularPeriodEquiv i f).symm (z • u.realRegularPeriodEquiv i f (a * x)) =
      a * (u.realRegularPeriodEquiv i f).symm (z • u.realRegularPeriodEquiv i f x) := by
  let e := u.realRegularPeriodEquiv i f
  let y := e.symm (z • e x)
  have hy : e y = z • e x := e.apply_symm_apply _
  change e.symm (z • e (a * x)) = a * y
  apply e.injective
  rw [e.apply_symm_apply]
  induction a using TensorProduct.inductionOn with
  | add a b ha hb => simp only [add_mul, map_add, smul_add, ha, hb]
  | tmul r a =>
    have hr : r ⊗ₜ[ℚ] a = r • ((1 : ℝ) ⊗ₜ[ℚ] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hr, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, smul_comm z r]
    change r • (z • u.realRegularPeriodEquiv i f (((1 : ℝ) ⊗ₜ[ℚ] a) * x)) =
      r • u.realRegularPeriodEquiv i f (((1 : ℝ) ⊗ₜ[ℚ] a) * y)
    rw [realRegularPeriodEquiv_left, realRegularPeriodEquiv_left, show u.realRegularPeriodEquiv i f y = _ from hy,
      map_smul]

/-- The transported complex structure is right multiplication by a
homomorphism in the actual real tensor algebra. -/
def realRegularPeriodHom (f : u.RegularPeriodFrame i) : ℂ →ₐ[ℝ] B := by
  let e := u.realRegularPeriodEquiv i f
  let m (z : ℂ) : B := e.symm (z • e 1)
  have hm (z : ℂ) (x : B) : e.symm (z • e x) = x * m z := by
    simpa only [mul_one] using u.complexScalar_left i f z x 1
  refine
    { toFun := m
      map_one' := by simp [m]
      map_zero' := by simp [m]
      map_add' := fun a b => by simp [m, add_smul]
      map_mul' := fun a b => ?_
      commutes' := fun r => ?_ }
  · change e.symm ((a * b) • e 1) = m a * m b
    rw [mul_comm a b, mul_smul, ← show e (m a) = a • e 1 from e.apply_symm_apply _]
    exact hm b (m a)
  · change e.symm ((algebraMap ℝ ℂ r) • e 1) = algebraMap ℝ B r
    rw [algebraMap_smul, map_smul, e.symm_apply_apply, Algebra.algebraMap_eq_smul_one]

set_option maxRecDepth 4000 in
/-- Right multiplication by the realized complex number agrees with the
complex scalar action of the original Lie space. -/
theorem realRegularPeriodHom_apply (z : ℂ) (x : B) :
    u.realRegularPeriodEquiv i f (x * u.realRegularPeriodHom i f z) =
      z • u.realRegularPeriodEquiv i f x := by
  have h1 := u.complexScalar_left i f z x 1
  change u.realRegularPeriodEquiv i f (x * (u.realRegularPeriodEquiv i f).symm
    (z • u.realRegularPeriodEquiv i f 1)) = _
  rw [← h1, LinearEquiv.apply_symm_apply]
  exact congrArg (fun y => z • u.realRegularPeriodEquiv i f y) (mul_one x)

end Langlands.AbelianScheme.ComplexExponentialSystem
