import Langlands.Algebra.MatrixAlgEquivInnerProof
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Specialization of a matrix splitting along a map to a field -/

noncomputable section

open scoped TensorProduct

namespace Langlands.Shimura.HarrisClozel

variable {F R K A I : Type} [Field F] [CommRing R] [Field K] [Ring A]
  [Algebra F R] [Algebra F K] [Algebra F A] [Fintype I] [DecidableEq I]
  (s : R ⊗[F] A ≃ₐ[R] Matrix I I R) (e : R →ₐ[F] K)

/-- Evaluate the splitting on `A`, then extend scalars to the field `K`. -/
def specializedSplitting : K ⊗[F] A →ₐ[K] Matrix I I K :=
  AlgHom.liftEquiv F K A _ (e.mapMatrix.comp
    ((s.toAlgHom.restrictScalars F).comp Algebra.TensorProduct.includeRight))

/-- The specialized map evaluates the original matrix entrywise. -/
theorem specializedSplitting_map (x : R ⊗[F] A) :
    specializedSplitting s e (Algebra.TensorProduct.map e (AlgHom.id F A) x) =
      e.mapMatrix (s x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul r a =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    change e r • e.mapMatrix (s (1 ⊗ₜ[F] a)) = _
    have h : r ⊗ₜ[F] a = r • ((1 : R) ⊗ₜ[F] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h, map_smul]
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

/-- A prescribed splitting over `K` agrees with entrywise evaluation up to a single
inner automorphism, uniformly on the entire source algebra. -/
theorem exists_conj_specializedSplitting [Nonempty I]
    (u : K ⊗[F] A ≃ₐ[K] Matrix I I K) :
    ∃ U : (Matrix I I K)ˣ, ∀ x : R ⊗[F] A,
      u (Algebra.TensorProduct.map e (AlgHom.id F A) x) =
        U.val * (s x).map e * (U⁻¹).val := by
  let f := (specializedSplitting s e).comp u.symm.toAlgHom
  have hi : Function.Injective f := f.toRingHom.injective
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective (f := f.toLinearMap)).mp hi
  let t := u.trans (AlgEquiv.ofBijective f ⟨hi, hs⟩)
  obtain ⟨U, hU⟩ := Langlands.MatrixAlgebra.exists_unit_conj_of_charts t u
  refine ⟨U, fun x => ?_⟩
  rw [hU]
  have ht (y : K ⊗[F] A) : t y = specializedSplitting s e y := by
    change specializedSplitting s e (u.symm (u y)) = _
    rw [u.symm_apply_apply]
  rw [ht, specializedSplitting_map]
  rfl

end Langlands.Shimura.HarrisClozel
