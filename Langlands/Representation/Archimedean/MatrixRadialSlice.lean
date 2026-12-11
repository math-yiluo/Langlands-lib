import Langlands.Representation.Archimedean.MatrixProductRadialFormula
import Langlands.Representation.Archimedean.RightEnvelopingSlice
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The matrix radial formula on a Cartesian slice -/

noncomputable section

open Filter Function Langlands.Analysis Langlands.Geometry.Manifold
open scoped ContDiff Manifold TensorProduct Topology

set_option autoImplicit false

namespace Langlands.Archimedean

open SmoothCartesianGerm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private def realWeight (L : ℂ ⊗[ℝ] F →ₗ[ℂ] ℂ) : F →L[ℝ] ℂ :=
  ((L.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ F 1)).toContinuousLinearMap

private theorem weight_tmul (L : ℂ ⊗[ℝ] F →ₗ[ℂ] ℂ) (c : ℂ) (v : F) :
    L (c ⊗ₜ[ℝ] v) = c * realWeight L v := by
  change L (c ⊗ₜ[ℝ] v) = c • L ((1 : ℂ) ⊗ₜ[ℝ] v)
  rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The coordinate function whose value in direction `y` is `c * exp (L (1 ⊗ y))`. -/
def matrixSliceCoordinate (L : ℂ ⊗[ℝ] F →ₗ[ℂ] ℂ) (c : ℂ) (y : F) : ℂ :=
  c * Complex.exp (realWeight L y)

private theorem contDiff_matrixSliceCoordinate (L : ℂ ⊗[ℝ] F →ₗ[ℂ] ℂ) (c : ℂ) :
    ContDiff ℝ ∞ (matrixSliceCoordinate L c) :=
  contDiff_const.mul (realWeight L).contDiff.cexp

/-- The germ of `matrixSliceCoordinate` at the chosen parameter. -/
def matrixSliceCoordinateGerm
    (x : F) (L : ℂ ⊗[ℝ] F →ₗ[ℂ] ℂ) (c : ℂ) : SmoothCartesianGerm x :=
  ofFunction (matrixSliceCoordinate L c) (contDiff_matrixSliceCoordinate L c).contDiffAt

private theorem complexDirectional_matrixSliceCoordinateGerm
    (x : F) (L : ℂ ⊗[ℝ] F →ₗ[ℂ] ℂ) (c : ℂ) (v : ℂ ⊗[ℝ] F) :
    complexDirectional x v (matrixSliceCoordinateGerm x L c) =
      L v • matrixSliceCoordinateGerm x L c := by
  induction v using TensorProduct.inductionOn with
  | tmul z v =>
    rw [complexDirectional_tmul, Derivation.smul_apply, weight_tmul, ← smul_smul]
    congr 1
    unfold matrixSliceCoordinateGerm
    rw [directional_ofFunction]
    apply (ofFunction_eq_iff
      (hg := (contDiff_matrixSliceCoordinate L c).contDiffAt.const_smul (realWeight L v))).mpr
    apply Eventually.of_forall
    intro y
    have hd := ((realWeight L).hasFDerivAt (x := y)).cexp.const_smul c
    change fderiv ℝ (matrixSliceCoordinate L c) y v = realWeight L v * matrixSliceCoordinate L c y
    rw [show fderiv ℝ (matrixSliceCoordinate L c) y =
      c • Complex.exp (realWeight L y) • realWeight L from hd.fderiv]
    simp only [smul_apply, smul_eq_mul, matrixSliceCoordinate]
    ac_rfl
  | add v w hv hw =>
    simp only [map_add, Derivation.add_apply, add_smul, hv, hw]

variable {E G B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [Fintype B] [DecidableEq B] {n : ℕ}

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
local notation "M" => Kostant.GLProd ℂ (fun _ : B => n)
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G
local notation "U" => UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra I G)
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ (L := 𝔤ℂ)
local notation "V" => UniversalEnvelopingAlgebra ℂ M
local notation "Test" => ManifoldTestFunction I G
local notation "basisUnit" => Kostant.unit ℂ (fun _ : B => n)
local notation "generator" => Kostant.gen ℂ (fun _ : B => n)
local notation "centralPower" => Kostant.gel ℂ (fun _ : B => n)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The diagonal entry of a matrix realization of a complexified slice tangent. -/
def matrixSliceWeight (e : 𝔤ℂ ≃ₗ⁅ℂ⁆ M) (χ : F → G) (v : B) (i : Fin n) :
    ℂ ⊗[ℝ] F →ₗ[ℂ] ℂ :=
  (((Matrix.entryLinearMap ℂ ℂ i i).comp (LinearMap.proj v)).comp e.toLinearEquiv.toLinearMap).comp
    ((sliceTangent χ).toLinearMap.baseChange ℂ)

/-- Transport a matrix enveloping element to the Lie group's enveloping algebra. -/
def matrixSliceEnvelopingMap (e : 𝔤ℂ ≃ₗ⁅ℂ⁆ M) : V →ₐ[ℂ] U :=
  Langlands.Algebra.LieEnvelopingEquiv.map e.symm.toLieHom

omit [T2Space G] [Fintype B] in
private theorem sliceMap_generator (e : 𝔤ℂ ≃ₗ⁅ℂ⁆ M) (v : B) (i j : Fin n) :
    matrixSliceEnvelopingMap e (generator v i j) = ι (e.symm (basisUnit v i j)) :=
  Langlands.Algebra.LieEnvelopingEquiv.map_generator e.symm.toLieHom (basisUnit v i j)

/-- A translated additive slice with a regular diagonal matrix realization satisfies the
product Vandermonde radial identity on the germ of each locally invariant test. -/
def MatrixRadialSliceStatement
    (e : 𝔤ℂ ≃ₗ⁅ℂ⁆ M) (χ : F → G) (hχ : ContMDiff J I ∞ χ)
    (a : G) (x : F) (c : B → Fin n → ℂ) (d : B → Fin n → ℂ ⊗[ℝ] F) : Prop :=
  have := ‹T2Space G›;
  let L := matrixSliceWeight e χ
  let coordinate := fun v i => matrixSliceCoordinate (L v i) (c v i)
  let A := fun v i => matrixSliceCoordinateGerm x (L v i) (c v i)
  let D := fun v i => complexDirectional x (d v i)
  let Δ := ∏ v, Matrix.det (Matrix.vandermonde (A v))
  χ 0 = 1 →
    (∀ y z, χ (y + z) = χ y * χ z) →
    (∀ v i, e (((sliceTangent χ).toLinearMap.baseChange ℂ) (d v i)) = basisUnit v i i) →
    (∀ v, Function.Injective (fun i => coordinate v i x)) →
    (∀ᶠ y in 𝓝 x, ∀ v i j, coordinate v j y •
      complexGroupAdjoint I (a * χ y) (e.symm (basisUnit v i j)) =
        coordinate v i y • e.symm (basisUnit v i j)) →
    ∀ f : Test, (∀ᶠ y in 𝓝 x, IsConjugationInvariantNear (f : G → ℂ) (a * χ y)) →
    let T := rightEnvelopingSliceEvaluation (fun y => a * χ y) (contMDiff_const.mul hχ) x f
    ∀ v r, Δ * T (matrixSliceEnvelopingMap e (centralPower v r)) =
      matrixRadialSpectralEvaluation (fun i => (D v i).toLinearMap)
        (fun i j => complexDirectional_commute x (d v i) (d v j))
        (matrixRadialPolynomialSymbol ℂ r) (Δ * T 1)

theorem matrixRadialSlice (e : 𝔤ℂ ≃ₗ⁅ℂ⁆ M) (χ : F → G) (hχ : ContMDiff J I ∞ χ)
    (a : G) (x : F) (c : B → Fin n → ℂ) (d : B → Fin n → ℂ ⊗[ℝ] F) :
    MatrixRadialSliceStatement e χ hχ a x c d := by
  classical
  dsimp only [MatrixRadialSliceStatement]
  intro h₀ hadd hd hreg had f hf
  let L := matrixSliceWeight e χ
  let coordinate := fun v i => matrixSliceCoordinate (L v i) (c v i)
  let A := fun v i => matrixSliceCoordinateGerm x (L v i) (c v i)
  let D := fun v i => complexDirectional x (d v i)
  let hD v i j := complexDirectional_commute x (d v i) (d v j)
  let Q := rightEnvelopingSliceEvaluation (fun y => a * χ y) (contMDiff_const.mul hχ) x f
  let m := matrixSliceEnvelopingMap e
  let T : V →ₗ[ℂ] SmoothCartesianGerm x := Q.comp m.toLinearMap
  have hunit (v : B) (i j : Fin n) (hij : i ≠ j) : IsUnit (A v i - A v j) := by
    change IsUnit (ofFunction (coordinate v i - coordinate v j)
      ((contDiff_matrixSliceCoordinate _ _).sub (contDiff_matrixSliceCoordinate _ _)).contDiffAt)
    exact isUnit_ofFunction _ (sub_ne_zero.mpr ((hreg v).ne hij))
  have heuler (v : B) (i : Fin n) (w : B) (j : Fin n) :
      D v i (A w j) = if w = v ∧ j = i then A w j else 0 := by
    change complexDirectional x (d v i) (matrixSliceCoordinateGerm x (L w j) (c w j)) = _
    rw [complexDirectional_matrixSliceCoordinateGerm]
    have h : L w j (d v i) = basisUnit v i i w j j := by
      exact congrArg (fun m : M => m w j j) (hd v i)
    rw [h]
    by_cases hw : w = v
    · subst w
      by_cases hj : j = i
      · subst j
        simp [Kostant.unit, Matrix.single, A]
      · simp [Kostant.unit, Matrix.single, hj, Ne.symm hj]
    · simp [Kostant.unit, hw]
  have hdiag (v : B) (i : Fin n) (u : V) :
      T (generator v i i * u) = D v i (T u) := by
    change Q (matrixSliceEnvelopingMap e (generator v i i * u)) = D v i (Q (m u))
    rw [map_mul, sliceMap_generator]
    rw [← hd v i, e.symm_apply_apply]
    exact rightEnvelopingSliceEvaluation_directional χ hχ h₀ hadd a x f (m u) (d v i)
  have ht (v : B) (i j : Fin n) (u : V) :
      A v j * T (generator v i j * u) = A v i * T (u * generator v i j) := by
    let X := e.symm (basisUnit v i j)
    change A v j * Q (matrixSliceEnvelopingMap e (generator v i j * u)) =
      A v i * Q (matrixSliceEnvelopingMap e (u * generator v i j))
    rw [map_mul (matrixSliceEnvelopingMap e) (generator v i j) u,
      map_mul (matrixSliceEnvelopingMap e) u (generator v i j), sliceMap_generator]
    let test (p : U) : F → ℂ := fun y => rightEnvelopingEvaluation (a * χ y) f p
    have htest (p : U) : ContDiff ℝ ∞ (test p) :=
      contMDiff_iff_contDiff.mp ((rightRegularTestEnvelopingAction p f).contMDiff.comp
        (contMDiff_const.mul hχ))
    change ofFunction (coordinate v j * test (ι X * m u))
      (((contDiff_matrixSliceCoordinate _ _).mul (htest _)).contDiffAt) =
      ofFunction (coordinate v i * test (m u * ι X))
        (((contDiff_matrixSliceCoordinate _ _).mul (htest _)).contDiffAt)
    apply ofFunction_eq_iff.mpr
    filter_upwards [had, hf] with y hy hyf
    let R := rightEnvelopingEvaluation (a * χ y) f
    change coordinate v j y * R (ι X * m u) = coordinate v i y * R (m u * ι X)
    rw [harishChandraRadialConjugationTrace (a * χ y) f hyf X]
    have h := congrArg (fun Y : 𝔤ℂ => R (m u * ι Y)) (hy v i j)
    simpa only [map_smul, mul_smul_comm, smul_eq_mul] using h
  intro v r
  simpa only [mul_one, map_one, T, m, LinearMap.comp_apply, AlgHom.toLinearMap_apply] using
    matrixProductRadialFormula A D hD hunit heuler T ht hdiag 1 (fun _ => Commute.one_left _) v r

end Langlands.Archimedean
