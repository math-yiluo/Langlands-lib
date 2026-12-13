import Langlands.Representation.Archimedean.DiagonalEnvelopingProjection
import Langlands.Representation.Archimedean.Kostant.ProductHighestWeight
import Langlands.Representation.Archimedean.LinearActionAndDual

/-!
# Infinitesimal characters of finite-dimensional matrix Levi modules

The highest weight of the contragredient gives a lowest-weight
covector for the original action. Evaluating the diagonal center
polynomial at this weight computes the central character.
-/

open Langlands.Algebra Langlands.Archimedean UniversalEnvelopingAlgebra
open MvPolynomial

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean.Kostant

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [Fintype I] [DecidableEq I] (n : I → ℕ)
  {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation "L" => GLProd ℂ n
local notation "U" => UniversalEnvelopingAlgebra ℂ (GLProd ℂ n)
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (GLProd ℂ n))

/-- Evaluate the diagonal center polynomial at the unshifted lower
weight in each factor. -/
def matrixLeviDiagonalCharacter (μ : ∀ i, Fin (n i) → ℂ) : Z →ₐ[ℂ] ℂ :=
  (aeval fun a : DiagonalCoordinate n => μ a.1 a.2).comp (diagonalCenterPolynomial n)

variable (ξ : GLProd ℂ n →ₗ⁅ℂ⁆ Module.End ℂ V) (f : Module.Dual ℂ V)
  (μ : ∀ i, Fin (n i) → ℂ)

local notation "A" => lift ℂ ξ

private theorem covector_diagonal_basis
    (h : ∀ X : L, (∀ (i : I) (a b : Fin (n i)), a ≠ b → X i a b = 0) →
      ∀ v, f (ξ X v) = (∑ i, ∑ p, μ i p * X i p p) * f v)
    (a : DiagonalCoordinate n) (v : V) :
    f (ξ (glBasis ℂ n ⟨a.1, a.2, a.2⟩) v) = μ a.1 a.2 * f v := by
  rw [← diagonalMatrices_basis]
  have hv := h (diagonalMatrices n (Pi.basisFun ℂ (DiagonalCoordinate n) a))
    (fun _ _ _ hij => Matrix.diagonal_apply_ne _ hij) v
  rwa [show (∑ i, ∑ p, μ i p * diagonalMatrices n (Pi.basisFun ℂ (DiagonalCoordinate n) a) i p p)
      = μ a.1 a.2 by
    simp only [diagonalMatrices_apply, Matrix.diagonal_apply_eq, Pi.basisFun_apply]
    let g (b : DiagonalCoordinate n) := μ b.1 b.2 * Pi.single (M := fun _ => ℂ) a 1 b
    change (∑ i, ∑ p, g ⟨i, p⟩) = _
    rw [← Fintype.sum_sigma g, Finset.sum_eq_single a]
    · simp [g]
    · intro b _ hba
      simp [g, Pi.single_eq_of_ne hba]
    · simp] at hv

private theorem covector_diagonalPolynomial
    (h : ∀ a : DiagonalCoordinate n, ∀ v,
      f (ξ (glBasis ℂ n ⟨a.1, a.2, a.2⟩) v) = μ a.1 a.2 * f v)
    (P : MvPolynomial (DiagonalCoordinate n) ℂ) (v : V) :
    f (A (diagonalPolynomialInclusion n P) v) =
      eval (fun a : DiagonalCoordinate n => μ a.1 a.2) P * f v := by
  induction P using MvPolynomial.induction_on generalizing v with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
      Module.algebraMap_end_apply, map_smul, smul_eq_mul, MvPolynomial.algebraMap_eq, eval_C]
  | add P Q hP hQ =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, hP, hQ, map_add, add_mul]
  | mul_X P a hP =>
    rw [map_mul, map_mul, Module.End.mul_apply, hP, diagonalPolynomialInclusion_X,
      lift_ι_apply, h, map_mul, eval_X, mul_assoc]

private theorem covector_kills_positiveWeightRightIdeal
    (h : ∀ (i : I) (a b : Fin (n i)), a < b → ∀ v, f (ξ (unit ℂ n i a b) v) = 0)
    {u : U} (hu : u ∈ UniversalEnveloping.positiveWeightRightIdeal (glBasis ℂ n) (deg n)) :
    ∀ v, f (A u v) = 0 := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨i, a, b⟩, hab, y, rfl⟩ := hu
    intro v
    rw [map_mul, Module.End.mul_apply, lift_ι_apply, glBasis_apply]
    exact h i a b ((deg_pos_iff n _).mp hab) _
  | zero => simp
  | add u w _ _ hu hw =>
    intro v
    simp only [map_add, LinearMap.add_apply, hu, hw, add_zero]
  | smul c u _ hu =>
    intro v
    simp only [map_smul, LinearMap.smul_apply, hu, smul_zero]

/-- The diagonal character is determined by any nonzero covector which
annihilates the strictly upper triangular matrices and has diagonal weight `μ`. -/
theorem matrixLeviDiagonalCharacter_eq_of_covector
    (χ : Z →ₐ[ℂ] ℂ) (hχ : ∀ z : Z, A z = χ z • 1) (hf : f ≠ 0)
    (hu : ∀ (i : I) (a b : Fin (n i)), a < b → ∀ v, f (ξ (unit ℂ n i a b) v) = 0)
    (hd : ∀ X : L, (∀ (i : I) (a b : Fin (n i)), a ≠ b → X i a b = 0) →
      ∀ v, f (ξ X v) = (∑ i, ∑ p, μ i p * X i p p) * f v) :
    χ = matrixLeviDiagonalCharacter n μ := by
  classical
  have he : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  obtain ⟨v, hv⟩ := he
  apply AlgHom.ext
  intro z
  have h := covector_kills_positiveWeightRightIdeal n ξ f hu (sub_diagonalCenterPolynomial_mem n z) v
  rw [map_sub, LinearMap.sub_apply, map_sub, hχ, LinearMap.smul_apply, Module.End.one_apply,
    map_smul, smul_eq_mul, covector_diagonalPolynomial n ξ f μ (covector_diagonal_basis n ξ f μ hd),
    sub_eq_zero] at h
  exact mul_right_cancel₀ hv h

/-- A nonzero finite-dimensional matrix Levi module with a scalar
central action has a lowest-weight covector computing that action. -/
def MatrixLeviLowestWeightStatement [FiniteDimensional ℂ V] [Nontrivial V]
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (χ : Z →ₐ[ℂ] ℂ) : Prop :=
  (∀ z : Z, lift ℂ π z = χ z • 1) →
  ∃ (μ : ∀ i, Fin (n i) → ℂ) (f : Module.Dual ℂ V),
    f ≠ 0 ∧ (∀ i, Monotone fun a => (μ i a).re) ∧
      (∀ X : L, (∀ (i : I) (a b : Fin (n i)), a ≠ b → X i a b = 0) →
        ∀ v, f (π X v) = (∑ i, ∑ p, μ i p * X i p p) * f v) ∧
      χ = matrixLeviDiagonalCharacter n μ

variable [FiniteDimensional ℂ V] [Nontrivial V]

theorem matrixLeviLowestWeight (χ : Z →ₐ[ℂ] ℂ) :
    MatrixLeviLowestWeightStatement n ξ χ := by
  classical
  intro hχ
  obtain ⟨f, wt, hf, hnat⟩ := exists_productHighestWeight (contragredientLie ξ)
  let μ : ∀ i, Fin (n i) → ℂ := fun i a => -wt i a
  have hMono (i : I) : Monotone fun a => (μ i a).re := by
    intro a b hab
    rcases lt_or_eq_of_le hab with hab | rfl
    · obtain ⟨k, hk⟩ := hnat i a b hab
      have h := congrArg Complex.re hk
      simp only [Complex.sub_re, Complex.natCast_re] at h
      simp only [μ, Complex.neg_re]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    · rfl
  have hu (i : I) (a b : Fin (n i)) (hab : a < b) (v : V) :
      f (ξ (unit ℂ n i a b) v) = 0 := by
    have h := hf.2.1 (unit ℂ n i a b) (fun j p q hqp => by
      rw [unit_apply ℂ n i a b ⟨j, p, q⟩]
      refine ite_eq_right (fun he => ?_)
      cases he
      exact (not_le_of_gt hab) hqp)
    exact neg_eq_zero.mp (LinearMap.congr_fun h v)
  have hd (X : L) (hX : ∀ (i : I) (a b : Fin (n i)), a ≠ b → X i a b = 0) (v : V) :
      f (ξ X v) = (∑ i, ∑ p, μ i p * X i p p) * f v := by
    have h := LinearMap.congr_fun (hf.2.2 X hX) v
    change -(f (ξ X v)) = (∑ i, ∑ p, wt i p * X i p p) * f v at h
    simp only [μ, neg_mul, Finset.sum_neg_distrib]
    simpa only [neg_neg] using congrArg Neg.neg h
  exact ⟨μ, f, hf.1, hMono, hd, matrixLeviDiagonalCharacter_eq_of_covector n ξ f μ χ hχ hf.1 hu hd⟩

end Langlands.Archimedean.Kostant
