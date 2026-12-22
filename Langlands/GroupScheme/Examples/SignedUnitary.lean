import Langlands.GroupScheme.Examples.QuasiSplitUnitary
import Langlands.Shimura.Unitary.KottwitzDualGroup

/-! # Unitary group schemes for the signed antidiagonal in arbitrary dimension -/

noncomputable section
set_option maxHeartbeats 900000
universe u
open CategoryTheory AlgebraicGeometry Algebra
open scoped TensorProduct CategoryTheory.MonObj Matrix

namespace Langlands.GroupScheme.SignedUnitary
open Shimura.KottwitzDual
open QuasiSplitUnitary (conjugation_involutive scalarConjugation scalarConjugation_involutive
  scalarConjugation_tmul tensorCoefficientMap)

variable {d : ℕ}

/-- Coordinate expression for conjugate transpose relative to the signed antidiagonal. -/
def adjoint {K : Type*} [CommRing K] (q : K → K) (M : Matrix (Fin d) (Fin d) K) :
    Matrix (Fin d) (Fin d) K := Matrix.of fun i j =>
  (-1) ^ i.rev.val * (-1) ^ j.rev.val * q (M j.rev i.rev)

theorem adjoint_eq_gram {K : Type*} [Field K] (q : K → K) (M : Matrix (Fin d) (Fin d) K) :
    adjoint q M = (signedAntidiagonal d K)ᵀ * (M.map q)ᵀ * signedAntidiagonal d K := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single j.rev, Matrix.mul_apply, Finset.sum_eq_single i.rev]
  · simp only [adjoint, Matrix.of_apply, signedAntidiagonal, Matrix.transpose_apply,
      Matrix.map_apply, Fin.rev_rev, ↓reduceIte]
    ring
  · intro k _ hk
    have h : i ≠ k.rev := fun e => hk (by rw [e, Fin.rev_rev])
    simp [signedAntidiagonal, h]
  · simp
  · intro k _ hk
    have h : j ≠ k.rev := fun e => hk (by rw [e, Fin.rev_rev])
    simp [signedAntidiagonal, h]
  · simp

private theorem sign_square (K : Type*) [CommRing K] (m : ℕ) :
    (-1 : K) ^ m * (-1) ^ m = 1 := by rw [← mul_pow]; simp

private theorem sign_reverse (K : Type*) [CommRing K] (i : Fin d) :
    (-1 : K) ^ i.rev.val * (-1) ^ i.val = (-1) ^ (d - 1) := by
  rw [← pow_add, Fin.val_rev]
  congr 1
  omega

/-- The two signs in each entry make the adjoint involutive in either parity. -/
def matrixInvolution {B K : Type*} [CommRing B] [CommRing K] [Algebra B K]
    (q : K ≃ₐ[B] K) (hq : Function.Involutive q) :
    Shimura.AlgebraInvolution B (Matrix (Fin d) (Fin d) K) where
  linear :=
    { toFun := adjoint q
      map_add' := by
        intro M N
        ext i j
        simp [adjoint, mul_add]
      map_smul' := by
        intro a M
        ext i j
        simp [adjoint] }
  map_one := by
    change adjoint q (1 : Matrix (Fin d) (Fin d) K) = 1
    ext i j
    by_cases h : i = j
    · subst j
      simp only [adjoint, Matrix.of_apply, Matrix.one_apply_eq, map_one, sign_square, mul_one]
    · have h' : j.rev ≠ i.rev := fun e => h (Fin.rev_injective e.symm)
      simp only [adjoint, Matrix.of_apply, Matrix.one_apply_ne h, Matrix.one_apply_ne h',
        map_zero, mul_zero]
  map_mul M N := by
    change adjoint q (M * N) = adjoint q N * adjoint q M
    ext i j
    simp only [adjoint, Matrix.of_apply, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum]
    refine Fintype.sum_equiv (Fin.revPerm : Equiv.Perm (Fin d)) _ _ ?_
    intro k
    simp only [Fin.revPerm_apply, Fin.rev_rev]
    calc
      _ = (-1 : K) ^ i.rev.val * (-1) ^ j.rev.val * (q (M j.rev k) * q (N k i.rev)) *
          ((-1) ^ k.val * (-1) ^ k.val) := by rw [sign_square, mul_one]
      _ = _ := by ring
  involutive M := by
    change adjoint q (adjoint q M) = M
    ext i j
    simp only [adjoint, Matrix.of_apply, map_mul, map_pow, map_neg, map_one, Fin.rev_rev, hq _]
    calc
      _ = ((-1 : K) ^ i.rev.val * (-1) ^ i.val) * ((-1) ^ j.rev.val * (-1) ^ j.val) *
          M i j := by ring
      _ = _ := by rw [sign_reverse, sign_reverse, sign_square, one_mul]

@[simp] theorem matrixInvolution_apply {B K : Type*} [CommRing B] [CommRing K] [Algebra B K]
    (q : K ≃ₐ[B] K) (hq : Function.Involutive q) (M : Matrix (Fin d) (Fin d) K) :
    matrixInvolution q hq M = adjoint q M := rfl

variable {F E : Type u} [Field F] [Field E] [Algebra F E] [IsQuadraticExtension F E]

def involution (d : ℕ) (c : E ≃ₐ[F] E) : Shimura.AlgebraInvolution F (Matrix (Fin d) (Fin d) E) :=
  matrixInvolution c (conjugation_involutive c)

theorem mem_unitary_iff (c : E ≃ₐ[F] E) (g : GL (Fin d) E) :
    g ∈ (involution d c).unitary ↔ (g.val.map c)ᵀ * signedAntidiagonal d E * g.val =
      signedAntidiagonal d E := by
  rw [Shimura.AlgebraInvolution.mem_unitary_iff, involution, matrixInvolution_apply,
    adjoint_eq_gram, mul_eq_one_comm]
  have h : IsUnit (signedAntidiagonal d E) := (signedAntidiagonalUnit d E).isUnit
  rw [← h.mul_right_inj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    signedAntidiagonal_mul_transpose, Matrix.one_mul, Matrix.mul_one]

variable {κ : Type u} [Fintype κ]

/-- The unitary group of the signed adjoint on the matrix algebra over the extension. -/
abbrev groupScheme (b : Module.Basis κ F (Matrix (Fin d) (Fin d) E)) (c : E ≃ₐ[F] E) :
    Langlands.GroupScheme (Spec (CommRingCat.of F)) :=
  Shimura.AlgebraInvolution.SchemeModel.unitaryGroupScheme b (involution d c)

section Points
variable (R : Type u) [CommRing R] [Algebra F R]
attribute [local instance] Algebra.TensorProduct.rightAlgebra

def matrixPoints (d : ℕ) (c : E ≃ₐ[F] E) : Subgroup (GL (Fin d) (E ⊗[F] R)) :=
  (matrixInvolution (scalarConjugation R c) (scalarConjugation_involutive R c)).unitary

def tensorMatrixEquiv : R ⊗[F] Matrix (Fin d) (Fin d) E ≃ₐ[R]
    Matrix (Fin d) (Fin d) (E ⊗[F] R) :=
  (Shimura.ComplexMatrix.tensorAlgEquiv F R E d).trans
    (Algebra.TensorProduct.commRight F R E).mapMatrix

omit [IsQuadraticExtension F E] in
@[simp] theorem tensorMatrixEquiv_tmul (r : R) (M : Matrix (Fin d) (Fin d) E) :
    tensorMatrixEquiv R (r ⊗ₜ[F] M) = fun i j => M i j ⊗ₜ[F] r := rfl

theorem tensorMatrixEquiv_involution (c : E ≃ₐ[F] E)
    (x : R ⊗[F] Matrix (Fin d) (Fin d) E) :
    tensorMatrixEquiv R ((involution d c).baseChange R x) =
      matrixInvolution (scalarConjugation R c) (scalarConjugation_involutive R c)
        (tensorMatrixEquiv R x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r M =>
    rw [Shimura.AlgebraInvolution.baseChange_tmul, tensorMatrixEquiv_tmul, tensorMatrixEquiv_tmul]
    change (fun i j => adjoint c M i j ⊗ₜ[F] r) =
      adjoint (scalarConjugation R c) (fun i j => M i j ⊗ₜ[F] r)
    ext i j
    simp only [adjoint, Matrix.of_apply, scalarConjugation_tmul, neg_one_pow_eq_ite]
    split_ifs <;> simp [TensorProduct.neg_tmul]
  | add x y hx hy => simp [hx, hy]

def algebraPointsEquiv (d : ℕ) (c : E ≃ₐ[F] E) :
    ((involution d c).baseChange R).unitary ≃* matrixPoints R d c :=
  Shimura.AlgebraInvolution.unitaryEquiv _ _ (tensorMatrixEquiv R)
    (tensorMatrixEquiv_involution R c)

end Points

section Coefficients
variable {R S : Type u} [CommRing R] [CommRing S] [Algebra F R] [Algebra F S]
attribute [local instance] Algebra.TensorProduct.rightAlgebra
omit [IsQuadraticExtension F E] in
/-- The tensor/matrix comparison commutes with every change of coefficients. -/
theorem tensorMatrixEquiv_changeCoefficients (f : R →ₐ[F] S)
    (x : R ⊗[F] Matrix (Fin d) (Fin d) E) :
    tensorMatrixEquiv S (Langlands.Shimura.AlgebraInvolution.changeCoefficients f x) =
      (tensorMatrixEquiv R x).map (tensorCoefficientMap f) := by
  induction x using TensorProduct.inductionOn with
  | tmul r M => rfl
  | add x y hx hy => simp [hx, hy, Matrix.map_add]

end Coefficients

/-- Points on every test scheme, through the existing unitary-model point equivalence. -/
def pointsEquiv (b : Module.Basis κ F (Matrix (Fin d) (Fin d) E)) (c : E ≃ₐ[F] E)
    (T : Over (Spec (CommRingCat.of F))) :
    (T ⟶ (groupScheme b c).X) ≃*
      matrixPoints ((algΓ (CommRingCat.of F)).obj T).unop d c :=
  (Langlands.Shimura.AlgebraInvolution.SchemeModel.unitaryPointsEquiv b (involution d c) T).trans
    (algebraPointsEquiv _ d c)

/-- Matrix coordinates of a point are the tensor/matrix image of its unitary coordinate. -/
theorem pointsEquiv_val (b : Module.Basis κ F (Matrix (Fin d) (Fin d) E))
    (c : E ≃ₐ[F] E) (T : Over (Spec (CommRingCat.of F)))
    (x : T ⟶ (groupScheme b c).X) :
    ((pointsEquiv b c T x).val : Matrix (Fin d) (Fin d)
      (E ⊗[F] ((algΓ (CommRingCat.of F)).obj T).unop)) =
      tensorMatrixEquiv _ ((Langlands.Shimura.AlgebraInvolution.SchemeModel.unitaryPointsEquiv
        b (involution d c) T x).val :
        ((algΓ (CommRingCat.of F)).obj T).unop ⊗[F] Matrix (Fin d) (Fin d) E) := rfl

/-- Restriction on any test scheme is entrywise application of the global-sections map. -/
theorem pointsEquiv_naturality (b : Module.Basis κ F (Matrix (Fin d) (Fin d) E))
    (c : E ≃ₐ[F] E) {T T' : Over (Spec (CommRingCat.of F))} (a : T' ⟶ T)
    (x : T ⟶ (groupScheme b c).X) :
    ((pointsEquiv b c T' (a ≫ x)).val : Matrix (Fin d) (Fin d)
      (E ⊗[F] ((algΓ (CommRingCat.of F)).obj T').unop)) =
      (((pointsEquiv b c T x).val : Matrix (Fin d) (Fin d)
        (E ⊗[F] ((algΓ (CommRingCat.of F)).obj T).unop))).map
          (tensorCoefficientMap ((algΓ (CommRingCat.of F)).map a).unop.hom) := by
  simp only [pointsEquiv_val,
    Langlands.Shimura.AlgebraInvolution.SchemeModel.unitaryPointsEquiv_naturality]
  exact tensorMatrixEquiv_changeCoefficients _ _

end Langlands.GroupScheme.SignedUnitary
