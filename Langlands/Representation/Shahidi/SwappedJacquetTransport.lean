import Langlands.Representation.Shahidi.JacquetIntegral

/-! # The swapped Jacquet integrand as an original integrand after `swapRank` -/

noncomputable section

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory

universe u uF uV

section Geometry

variable (M N : ℕ) (R : Type u) [CommRing R]

/-- Transporting the rank back and forth is the identity. -/
@[simp] theorem swapRank_swapRank (g : Langlands.GeneralLinear (M + N) R) :
    swapRank M N R (swapRank N M R g) = g := by
  ext i j
  rfl

/-- The Weyl representative of type `(N, M)`, read on `GL_(M+N)`, is the inverse of the
representative of type `(M, N)`. -/
theorem swapRank_blockWeyl :
    swapRank M N R (blockWeyl N M R) = (blockWeyl M N R)⁻¹ := by
  rw [blockWeyl, blockWeyl, GeneralLinear.permutation_inv]
  ext i j
  change GeneralLinear.permutation (N + M) R (blockWeylPermutation N M)
      (Fin.cast (Nat.add_comm M N) i) (Fin.cast (Nat.add_comm M N) j) =
    GeneralLinear.permutation (M + N) R (blockWeylPermutation M N)⁻¹ i j
  rw [GeneralLinear.permutation_entry, GeneralLinear.permutation_entry]
  congr 1
  apply propext
  induction j using Fin.addCases with
  | left j =>
    have h := blockWeylPermutation_first N M j
    have h' := blockWeylPermutation_symm_first M N j
    rw [Equiv.Perm.inv_def, h']
    change blockWeylPermutation N M (Fin.cast (Nat.add_comm M N) (j.castAdd N)) = _ ↔ _
    rw [h]
    simp only [Fin.ext_iff, Fin.val_natAdd, Fin.val_cast]
  | right j =>
    have h := blockWeylPermutation_second N M j
    have h' := blockWeylPermutation_symm_second M N j
    rw [Equiv.Perm.inv_def, h']
    change blockWeylPermutation N M (Fin.cast (Nat.add_comm M N) (j.natAdd M)) = _ ↔ _
    rw [h]
    simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_cast]

/-- The exchanged radical of type `(N, M)`, read on `GL_(M+N)`, is the original radical
of type `(M, N)`. -/
theorem swapRank_intertwiningUnipotent (a : Matrix (Fin M) (Fin N) R) :
    swapRank M N R (intertwiningUnipotent N M R a) = upper M N R a :=
  swapRank_swapRank M N R _

end Geometry

variable {F : Type uF} [Field F] [TopologicalSpace F]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable (m n : ℕ) (ψ : UnitaryAdditiveCharacter F) (ℓ : V →ₗ[ℂ] ℂ)

/-- The conjugate character of the original radical of type `(m+1, n+1)` is the
conjugate character of the exchanged radical of type `(n+1, m+1)`. -/
theorem upperJacquetKernel_eq_intertwiningJacquetKernel
    (a : Matrix (Fin (m + 1)) (Fin (n + 1)) F) :
    upperJacquetKernel m n ψ a = intertwiningJacquetKernel n m ψ a := by
  simp only [upperJacquetKernel, intertwiningJacquetKernel, upperCharacter_apply,
    intertwiningCharacter_apply]
  congr 2
  have hc : n + 1 + m = m + 1 + n := by omega
  refine (Fintype.sum_equiv (finCongr hc) _ _ fun i => ?_).symm
  change upper (m + 1) (n + 1) F a (Fin.cast (Nat.add_comm (m + 1) (n + 1)).symm i.castSucc)
      (Fin.cast (Nat.add_comm (m + 1) (n + 1)).symm i.succ) =
    upper (m + 1) (n + 1) F a (finCongr hc i).castSucc (finCongr hc i).succ
  congr 1

/-- The swapped scalar Jacquet integrand of `B` is the original scalar integrand,
with the block sizes exchanged, of `B ∘ swapRank`. -/
theorem swappedJacquetIntegrand_eq_swapRank
    (B : Langlands.GeneralLinear (m + 1 + (n + 1)) F → V) :
    swappedJacquetIntegrand m n ψ ℓ B =
      jacquetIntegrand n m ψ ℓ (fun g => B (swapRank (m + 1) (n + 1) F g)) := by
  funext a
  rw [swappedJacquetIntegrand_apply, jacquetIntegrand_apply,
    upperJacquetKernel_eq_intertwiningJacquetKernel, map_mul, swapRank_blockWeyl,
    swapRank_intertwiningUnipotent]

variable [MeasurableSpace F]

/-- The swapped stabilized Jacquet integral of `B` is the original stabilized integral,
with the block sizes exchanged, of `B ∘ swapRank`. -/
theorem hasSwappedJacquetIntegral_iff_swapRank
    (μ : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F))
    (B : Langlands.GeneralLinear (m + 1 + (n + 1)) F → V) (z : ℂ) :
    HasSwappedJacquetIntegral m n ψ ℓ μ B z ↔
      HasJacquetIntegral n m ψ ℓ μ (fun g => B (swapRank (m + 1) (n + 1) F g)) z := by
  rw [HasSwappedJacquetIntegral, HasJacquetIntegral, swappedJacquetIntegrand_eq_swapRank]

end Langlands.Shahidi
