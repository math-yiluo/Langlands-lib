import Langlands.GroupScheme.Examples.FiniteHermitianNormCount
import Langlands.GroupScheme.Examples.HermitianNondegenerateCoordinates
import Langlands.GroupScheme.Examples.SU3RootHeisenbergComparison
import Mathlib.LinearAlgebra.Basis.SMul

/-! # Orthonormal bases of finite Hermitian spaces -/

noncomputable section

open Module
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.GroupScheme.FiniteHermitian

open SU3Root

universe u v

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]

/-- In a separable quadratic field extension the norm becomes the product of
an element with its conjugate. -/
theorem algebraMap_norm_eq_bar_mul (x : L) :
    algebraMap K L (Algebra.norm K x) = (fieldInvolution K L).bar x * x := by
  classical
  rw [Algebra.norm_eq_prod_automorphisms, quadratic_aut_univ K L]
  simp [Ne.symm (conjugation_ne_one K L), mul_comm]

variable {V : Type v} [AddCommGroup V] [Module L V]
  (h : V →ₗ[L] V →ₛₗ[(fieldInvolution K L).bar.toRingHom] L)

/-- An orthonormal family is orthogonal and has unit self-pairings. -/
def IsOrthonormal {ι : Type*} (b : ι → V) : Prop :=
  h.IsOrthoᵢ b ∧ ∀ i, h (b i) (b i) = 1

/-- A nondegenerate Hermitian form over a quadratic extension of finite fields has
an orthonormal basis. -/
theorem exists_orthonormalBasis [Finite L] [FiniteDimensional L V]
    (hbar : ∀ x y, (fieldInvolution K L).bar (h x y) = h y x)
    (hn : ∀ x, (∀ y, h x y = 0) → x = 0) :
    ∃ b : Basis (Fin (finrank L V)) L V, IsOrthonormal h b := by
  obtain ⟨b, hb, hb₀⟩ := HermitianRoot.exists_orthogonal_basis_of_separatingLeft h hbar hn
  choose a ha using fun i => exists_algebraMap_eq_of_conjugation_eq K L (hbar (b i) (b i))
  have ha₀ (i : Fin (finrank L V)) : a i ≠ 0 := by
    intro hi
    exact hb₀ i (by rw [← ha i, hi, map_zero])
  have hex (i : Fin (finrank L V)) :
      ∃ w : Lˣ, Algebra.norm K (w : L) = (a i)⁻¹ := by
    obtain ⟨w, hw⟩ := FiniteField.unitsMap_norm_surjective K L
      (Units.mk0 (a i)⁻¹ (inv_ne_zero (ha₀ i)))
    exact ⟨w, congrArg Units.val hw⟩
  choose w hw using hex
  refine ⟨b.unitsSMul w, ?_, ?_⟩
  · intro i j hij
    simp only [Function.onFun, Basis.unitsSMul_apply, Units.smul_def, map_smul,
      LinearMap.smul_apply, map_smulₛₗ, smul_eq_mul]
    rw [hb hij]
    simp
  · intro i
    have hnorm : (fieldInvolution K L).bar (w i : L) * (w i : L) =
        algebraMap K L (a i)⁻¹ := by
      rw [← algebraMap_norm_eq_bar_mul (K := K), hw i]
    simp only [Basis.unitsSMul_apply, Units.smul_def, map_smul, LinearMap.smul_apply,
      map_smulₛₗ, smul_eq_mul]
    change (fieldInvolution K L).bar (w i : L) * ((w i : L) * h (b i) (b i)) = 1
    rw [← mul_assoc, hnorm, ← ha i, ← map_mul, inv_mul_cancel₀ (ha₀ i), map_one]

/-- In orthonormal coordinates a Hermitian pairing has all its diagonal weights
equal to one. -/
theorem pairing_eq_sum_of_orthonormal {ι : Type*} [Fintype ι]
    (b : Basis ι L V) (hb : IsOrthonormal h b) (x y : V) :
    h x y = ∑ i, b.equivFun x i * (fieldInvolution K L).bar (b.equivFun y i) := by
  rw [HermitianRoot.pairing_eq_diagonal_sum h b hb.1]
  simp only [hb.2, one_mul]

/-- Orthonormal coordinates identify the vectors of self-pairing one with the
vectors whose sum of field norms is one. -/
def normOneEquiv {n : ℕ} (b : Basis (Fin n) L V) (hb : IsOrthonormal h b) :
    {x : V // h x x = 1} ≃ NormOneVectors K L n :=
  b.equivFun.toEquiv.subtypeEquiv fun x => by
    change h x x = 1 ↔ diagonalNorm K L (b.equivFun x) = 1
    have hx : h x x = algebraMap K L (diagonalNorm K L (b.equivFun x)) := by
      rw [pairing_eq_sum_of_orthonormal h b hb, diagonalNorm, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [algebraMap_norm_eq_bar_mul, mul_comm]
    rw [hx, ← map_one (algebraMap K L), (algebraMap K L).injective.eq_iff]

end Langlands.GroupScheme.FiniteHermitian
