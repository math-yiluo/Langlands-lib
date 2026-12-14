import Langlands.Algebra.ReducedNormFiniteChart
import Langlands.Algebra.CentralSimpleScalarExtension
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Determinant polynomials in central simple splitting charts -/
noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open Langlands.CentralSimple MvPolynomial
open scoped TensorProduct

variable {R S I : Type*} [CommRing R] [CommRing S] [Fintype I] {n : ℕ}

/-- The determinant of the matrix of linear forms belonging to a family of matrices. -/
def pencil (a : I → Matrix (Fin n) (Fin n) R) : MvPolynomial I R :=
  (Matrix.of fun r c => ∑ i, C (a i r c) * X i).det

theorem pencil_map (f : R →+* S) (a : I → Matrix (Fin n) (Fin n) R) :
    MvPolynomial.map f (pencil a) = pencil (fun i => (a i).map f) := by
  unfold pencil
  rw [RingHom.map_det]
  congr 1
  ext r c
  simp [RingHom.mapMatrix_apply]

theorem pencil_eval (a : I → Matrix (Fin n) (Fin n) R) (z : I → R) :
    eval z (pencil a) = (∑ i, z i • a i).det := by
  unfold pencil
  rw [RingHom.map_det]
  congr 1
  ext r c
  simp [RingHom.mapMatrix_apply, Matrix.sum_apply, mul_comm]

theorem pencil_transpose (a : I → Matrix (Fin n) (Fin n) R) :
    pencil (fun i => (a i).transpose) = pencil a := by
  unfold pencil
  exact Matrix.det_transpose (Matrix.of fun r c => ∑ i, C (a i r c) * X i)

variable {K A F : Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A] [Field F]
    [NeZero n]

private def fullChart [Algebra K F] (hd : Module.finrank K A = n ^ 2)
    (f : A →+* Matrix (Fin n) (Fin n) F)
    (hf : ∀ x, f (algebraMap K A x) = Matrix.scalar _ (algebraMap K F x)) :
    F ⊗[K] A ≃ₐ[F] Matrix (Fin n) (Fin n) F := by
  let g : A →ₐ[K] Matrix (Fin n) (Fin n) F := { f with commutes' := hf }
  let e := AlgHom.liftEquiv K F A (Matrix (Fin n) (Fin n) F) g
  letI : IsSimpleRing (F ⊗[K] A) := isSimpleRing_baseChange K A F
  have h : Function.Injective e := e.toRingHom.injective
  refine AlgEquiv.ofBijective e ⟨h, ?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := e.toLinearMap) ?_).mp h
  rw [Module.finrank_baseChange, hd, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one, pow_two]

/-- Two full matrix realizations over the same embedding have the same
pencil, without choosing a conjugating matrix. -/
theorem pencil_eq [Infinite F] (j : K →+* F) (hd : Module.finrank K A = n ^ 2)
    (f g : A →+* Matrix (Fin n) (Fin n) F)
    (hf : ∀ x, f (algebraMap K A x) = Matrix.scalar _ (j x))
    (hg : ∀ x, g (algebraMap K A x) = Matrix.scalar _ (j x)) (a : I → A) :
    pencil (f ∘ a) = pencil (g ∘ a) := by
  let : Algebra K F := j.toAlgebra
  apply MvPolynomial.funext
  intro z
  have he (f : A →+* Matrix (Fin n) (Fin n) F)
      (hf : ∀ x, f (algebraMap K A x) = Matrix.scalar _ (j x)) :
      eval z (pencil (f ∘ a)) = reducedNorm K A F (∑ i, z i ⊗ₜ[K] a i) := by
    rw [pencil_eval, reducedNorm_eq_chart_det_fintype K A (fullChart hd f hf), map_sum]
    rfl
  exact (he f hf).trans (he g hg).symm

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
