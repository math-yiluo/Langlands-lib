import Langlands.Representation.RealReductive.Regular
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Projection

/-! # The Weyl discriminant as a quotient of polynomial functions -/

noncomputable section

open Polynomial
open scoped Matrix Pointwise

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

section PolynomialFunctions

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]

private def polynomialEval (x : A) : polynomialFunctions A →+* ℝ where
  toFun p := p.val x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

omit [FiniteDimensional ℝ A] in
private theorem polynomial_comp_linear (f : A →ₗ[ℝ] A) {p : A → ℝ}
    (hp : p ∈ polynomialFunctions A) : (fun x => p (f x)) ∈ polynomialFunctions A := by
  induction hp using Algebra.adjoin_induction with
  | mem l hl =>
    obtain ⟨l, rfl⟩ := hl
    exact dual_mem_polynomialFunctions (l.comp f)
  | algebraMap c => exact const_mem_polynomialFunctions c
  | add _ _ _ _ hp hq => exact Subalgebra.add_mem _ hp hq
  | mul _ _ _ _ hp hq => exact Subalgebra.mul_mem _ hp hq

private theorem polynomial_apply_mul {f g : A → A}
    (hf : ∀ l : Module.Dual ℝ A, (fun x => l (f x)) ∈ polynomialFunctions A)
    (hg : ∀ l : Module.Dual ℝ A, (fun x => l (g x)) ∈ polynomialFunctions A)
    (l : Module.Dual ℝ A) : (fun x => l (f x * g x)) ∈ polynomialFunctions A := by
  let b := Module.finBasis ℝ A
  let L i := l.comp (LinearMap.mulLeft ℝ (b i))
  have h : (fun x => l (f x * g x)) =
      ∑ i, (fun x => b.coord i (f x)) * (fun x => L i (g x)) := by
    funext x
    have e : f x * g x = ∑ i, b.coord i (f x) • (b i * g x) := calc
      _ = (∑ i, b.coord i (f x) • b i) * g x := by
        congr 1
        exact (b.sum_repr (f x)).symm
      _ = _ := by simp only [Finset.sum_mul, smul_mul_assoc]
    rw [e, map_sum]
    simp only [Finset.sum_apply, Pi.mul_apply, map_smul, smul_eq_mul, L, LinearMap.comp_apply,
      LinearMap.mulLeft_apply]
  rw [h]
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hf (b.coord i)) (hg (L i))

private abbrev leftIndex (A : Type u) [Ring A] [Algebra ℝ A] :=
  Fin (Module.finrank ℝ A)

private def leftPolynomialMatrix : Matrix (leftIndex A) (leftIndex A) (polynomialFunctions A) :=
  let b := Module.finBasis ℝ A
  Matrix.of fun i j => ⟨fun x => b.coord i (x * b j),
    dual_mem_polynomialFunctions ((b.coord i).comp (LinearMap.mulRight ℝ (b j)))⟩

private theorem leftPolynomialMatrix_eval (x : A) :
    (polynomialEval x).mapMatrix (leftPolynomialMatrix (A := A)) =
      (LinearMap.toMatrixAlgEquiv (Module.finBasis ℝ A)) (Algebra.lmul ℝ A x) := by
  ext i j
  rw [LinearMap.toMatrixAlgEquiv_apply]
  rfl

/-- The determinant of left multiplication, viewed as a polynomial function on the algebra. -/
def leftDeterminantPolynomial : polynomialFunctions A :=
  (leftPolynomialMatrix (A := A)).det

theorem leftDeterminantPolynomial_ne_zero (a : Aˣ) :
    (leftDeterminantPolynomial (A := A)).val (a : A) ≠ 0 := by
  change polynomialEval (a : A) leftDeterminantPolynomial ≠ 0
  rw [leftDeterminantPolynomial, (polynomialEval (a : A)).map_det, leftPolynomialMatrix_eval]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp ((Units.isUnit a).map
    ((LinearMap.toMatrixAlgEquiv (Module.finBasis ℝ A)).toAlgHom.comp (Algebra.lmul ℝ A)))).ne_zero

private def inverseNumeratorVector : leftIndex A → polynomialFunctions A :=
  (leftPolynomialMatrix (A := A)).adjugate *ᵥ
    fun i => algebraMap ℝ (polynomialFunctions A) ((Module.finBasis ℝ A).coord i 1)

private def inverseNumerator (x : A) : A :=
  (Module.finBasis ℝ A).equivFun.symm fun i => polynomialEval x (inverseNumeratorVector i)

private theorem polynomial_inverseNumerator (l : Module.Dual ℝ A) :
    (fun x => l (inverseNumerator x)) ∈ polynomialFunctions A := by
  let b := Module.finBasis ℝ A
  have he : (fun x => l (inverseNumerator x)) =
      ∑ i, (fun _ : A => l (b i)) * (inverseNumeratorVector i).val := by
    funext x
    change l (b.equivFun.symm _) = _
    rw [b.equivFun_symm_apply, map_sum]
    simp only [Finset.sum_apply, Pi.mul_apply, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [he]
  exact Subalgebra.sum_mem _ fun i _ =>
    Subalgebra.mul_mem _ (const_mem_polynomialFunctions _) (inverseNumeratorVector i).property

private theorem inverseNumerator_unit (a : Aˣ) :
    inverseNumerator (a : A) = (leftDeterminantPolynomial (A := A)).val a • (↑a⁻¹ : A) := by
  let b := Module.finBasis ℝ A
  let φ := polynomialEval (a : A)
  let M := (LinearMap.toMatrixAlgEquiv b) (Algebra.lmul ℝ A (a : A))
  have hM : φ.mapMatrix (leftPolynomialMatrix (A := A)) = M := leftPolynomialMatrix_eval (a : A)
  have hdet : φ (leftDeterminantPolynomial (A := A)) = M.det := by
    rw [leftDeterminantPolynomial, φ.map_det, hM]
  apply b.equivFun.injective
  change b.equivFun (b.equivFun.symm _) = b.equivFun (φ leftDeterminantPolynomial • (↑a⁻¹ : A))
  rw [LinearEquiv.apply_symm_apply, map_smul, hdet]
  have hvec : (fun i => φ (inverseNumeratorVector i)) = M.adjugate *ᵥ b.equivFun 1 := by
    funext i
    simp only [inverseNumeratorVector, φ.map_mulVec]
    change (φ.mapMatrix (leftPolynomialMatrix (A := A)).adjugate *ᵥ b.equivFun 1) i = _
    rw [φ.map_adjugate, hM]
  rw [hvec]
  have he : M *ᵥ b.equivFun (↑a⁻¹ : A) = b.equivFun 1 := by
    change (LinearMap.toMatrix b b (Algebra.lmul ℝ A (a : A))) *ᵥ b.repr (↑a⁻¹ : A) = b.repr 1
    rw [LinearMap.toMatrix_mulVec_repr]
    simp
  rw [← he, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]

end PolynomialFunctions

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

private theorem exists_discriminantCoefficientNumerator (j : ℕ) :
    ∃ p : polynomialFunctions A, ∀ g : G,
      p.val (R.toUnits g) = (leftDeterminantPolynomial (A := A)).val (R.toUnits g) ^
        Module.finrank ℝ R.lieAlgebra * R.weylDiscriminantCoefficients g j := by
  classical
  let b := Module.finBasis ℝ R.lieAlgebra
  obtain ⟨q, hq⟩ := R.lieAlgebra.toSubmodule.exists_isCompl
  let proj := R.lieAlgebra.toSubmodule.projectionOnto q hq
  let L i := (b.coord i).comp proj
  let index := Fin (Module.finrank ℝ R.lieAlgebra)
  let S := polynomialFunctions A
  let N : Matrix index index S := Matrix.of fun i k =>
    ⟨fun x => L i (x * (b k : A) * inverseNumerator x),
      polynomial_apply_mul
        (fun l => dual_mem_polynomialFunctions (l.comp (LinearMap.mulRight ℝ (b k : A))))
        polynomial_inverseNumerator (L i)⟩
  let C₀ := (C : S →+* S[X])
  let Q : Matrix index index S[X] :=
    C (leftDeterminantPolynomial (A := A)) • Matrix.scalar index (X + C 1) - C₀.mapMatrix N
  refine ⟨Q.det.coeff j, fun g => ?_⟩
  let a := R.toUnits g
  let φ := polynomialEval (a : A)
  let d := φ leftDeterminantPolynomial
  let M := LinearMap.toMatrix b b (R.adjoint g).toLinearMap
  have hN : φ.mapMatrix N = d • M := by
    ext i k
    change L i ((a : A) * (b k : A) * inverseNumerator (a : A)) = d * M i k
    rw [inverseNumerator_unit, mul_smul_comm, map_smul, smul_eq_mul,
      show (leftDeterminantPolynomial (A := A)).val a = d from rfl]
    congr 1
    simp only [L, LinearMap.comp_apply, M, LinearMap.toMatrix_apply, Module.Basis.coord_apply]
    rw [show (a : A) * (b k : A) * (↑a⁻¹ : A) = ↑(R.adjoint g (b k)) from
      (R.coe_adjoint_apply g (b k)).symm]
    rw [Submodule.projectionOnto_apply_left]
    rfl
  have hQ : (mapRingHom φ).mapMatrix Q =
      C d • (Matrix.scalar index (X + C 1) - (C : ℝ →+* ℝ[X]).mapMatrix M) := by
    apply Matrix.ext
    intro i k
    by_cases h : i = k
    · subst k
      have e : φ (N i i) = d * M i i := congrArg (fun T : Matrix index index ℝ => T i i) hN
      simp [Q, C₀, RingHom.mapMatrix_apply, Matrix.scalar_apply, e, mul_sub, d]
    have e : φ (N i k) = d * M i k := congrArg (fun T : Matrix index index ℝ => T i k) hN
    simp [Q, C₀, RingHom.mapMatrix_apply, Matrix.scalar_apply, h, e, d]
  let ψ := eval₂RingHom (C : ℝ →+* ℝ[X]) (X + C 1)
  have hψ : ψ.mapMatrix M.charmatrix =
      Matrix.scalar index (X + C 1) - (C : ℝ →+* ℝ[X]).mapMatrix M := by
    apply Matrix.ext
    intro i k
    by_cases h : i = k
    · subst k
      simp [RingHom.mapMatrix_apply, Matrix.scalar_apply, ψ]
    · simp [RingHom.mapMatrix_apply, Matrix.scalar_apply, h, ψ]
  have hcoeff : (ψ M.charmatrix.det).coeff j = R.weylDiscriminantCoefficients g j := by
    change (M.charpoly.comp (X + C 1)).coeff j = _
    dsimp only [M]
    rw [LinearMap.charpoly_toMatrix, weylDiscriminantCoefficients]
  change φ (Q.det.coeff j) = d ^ Module.finrank ℝ R.lieAlgebra * R.weylDiscriminantCoefficients g j
  calc
    φ (Q.det.coeff j) = (Q.det.map φ).coeff j := (coeff_map φ j).symm
    _ = ((mapRingHom φ).mapMatrix Q).det.coeff j :=
      congrArg (fun p : ℝ[X] => p.coeff j) ((mapRingHom φ).map_det Q)
    _ = _ := by
      rw [hQ, ← hψ, Matrix.det_smul, ← map_pow, coeff_C_mul, ← ψ.map_det, hcoeff]
      simp [index]

private theorem exists_discriminantNumerator :
    ∃ p : polynomialFunctions A, ∀ g : G,
      p.val (R.toUnits g) = (leftDeterminantPolynomial (A := A)).val (R.toUnits g) ^
        Module.finrank ℝ R.lieAlgebra * R.weylDiscriminant g := by
  unfold weylDiscriminant
  exact R.exists_discriminantCoefficientNumerator _

/-- A polynomial function which restricts to the Weyl discriminant times a power of the
determinant of left multiplication. -/
def weylDiscriminantNumerator : polynomialFunctions A :=
  R.exists_discriminantNumerator.choose

theorem weylDiscriminantNumerator_apply (g : G) :
    R.weylDiscriminantNumerator.val (R.toUnits g) =
      (leftDeterminantPolynomial (A := A)).val (R.toUnits g) ^
        Module.finrank ℝ R.lieAlgebra * R.weylDiscriminant g :=
  R.exists_discriminantNumerator.choose_spec g

theorem isRegular_iff_weylDiscriminantNumerator_ne_zero (g : G) :
    R.IsRegular g ↔ R.weylDiscriminantNumerator.val (R.toUnits g) ≠ 0 := by
  rw [IsRegular, R.weylDiscriminantNumerator_apply]
  simp [mul_eq_zero, leftDeterminantPolynomial_ne_zero]

theorem isOpen_regularSet : IsOpen R.regularSet := by
  have h : Continuous (fun g : G => R.weylDiscriminantNumerator.val (R.toUnits g)) :=
    (continuous_of_mem_polynomialFunctions R.weylDiscriminantNumerator.property).comp
      (Units.continuous_val.comp R.isEmbedding.continuous)
  simpa only [regularSet, R.isRegular_iff_weylDiscriminantNumerator_ne_zero,
    Set.preimage_ofPred_eq] using
    (isOpen_ne (x := (0 : ℝ))).preimage h

/-- For connected real points, vanishing on any connected component implies vanishing
on the whole group for a polynomial function on the ambient algebra. -/
theorem polynomial_eq_zero_of_eq_zero_on_connectedComponent (hR : R.IsConnectedRealPoints)
    {p : A → ℝ} (hp : p ∈ polynomialFunctions A) (g : G)
    (hzero : ∀ x ∈ connectedComponent g, p (R.toUnits x) = 0) :
    ∀ x : G, p (R.toUnits x) = 0 := by
  let e : G ≃ₜ R.hull := R.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (congrArg (fun H : Subgroup Aˣ => (H : Set Aˣ)) hR.1))
  have he (x : G) : (e x : Aˣ) = R.toUnits x := rfl
  have he1 : e 1 = 1 := Subtype.ext ((he 1).trans (map_one _))
  have he1inv : e.symm 1 = 1 := by rw [← he1, e.symm_apply_apply]
  let q (x : A) := p ((R.toUnits g : A) * x)
  have hq : q ∈ polynomialFunctions A :=
    polynomial_comp_linear (LinearMap.mulLeft ℝ (R.toUnits g : A)) hp
  have hqzero (u : R.hull) (hu : u ∈ connectedComponent (1 : R.hull)) : q (u : Aˣ) = 0 := by
    have hx : e.symm u ∈ connectedComponent (1 : G) := by
      rw [← he1inv]
      exact e.symm.continuous.image_connectedComponent_subset 1 ⟨u, hu, rfl⟩
    have hgx : g * e.symm u ∈ connectedComponent g := by
      have heq : g • connectedComponent (1 : G) = connectedComponent g := by
        simpa only [mul_one] using smul_connectedComponent g (1 : G)
      rw [← heq]
      exact ⟨e.symm u, hx, rfl⟩
    have h := hzero _ hgx
    rw [map_mul, Units.val_mul, ← he (e.symm u), e.apply_symm_apply] at h
    exact h
  intro x
  have h := hR.2 q hq hqzero (R.toUnits (g⁻¹ * x)) (R.toUnits_mem_hull _)
  change p ((R.toUnits g : A) * (R.toUnits (g⁻¹ * x) : A)) = 0 at h
  rwa [← Units.val_mul, ← map_mul, mul_inv_cancel_left] at h

theorem exists_isRegular_mem_connectedComponent (hR : R.IsConnectedRealPoints) (g : G) :
    ∃ x ∈ connectedComponent g, R.IsRegular x := by
  classical
  by_contra! h
  have hzero := R.polynomial_eq_zero_of_eq_zero_on_connectedComponent hR
    R.weylDiscriminantNumerator.property g fun x hx =>
      not_ne_iff.mp (fun hne => h x hx ((R.isRegular_iff_weylDiscriminantNumerator_ne_zero x).mpr hne))
  have hex : ∃ x ∈ connectedComponent (1 : G), R.IsRegular x := by
    unfold IsRegular weylDiscriminant
    exact Nat.find_spec (p := fun j => ∃ x ∈ connectedComponent (1 : G),
      R.weylDiscriminantCoefficients x j ≠ 0) _
  obtain ⟨x, _, hx⟩ := hex
  exact (R.isRegular_iff_weylDiscriminantNumerator_ne_zero x).mp hx (hzero x)

end RealReductiveGroup

end Langlands.RealReductive
