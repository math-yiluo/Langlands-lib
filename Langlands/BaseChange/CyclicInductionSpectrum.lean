import Langlands.BaseChange.CyclicInductionTransfer
import Langlands.Representation.Whittaker.Iwasawa
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Langlands.Algebra.ReducedNormSubfield

/-! # The characteristic polynomial of restriction of scalars -/

noncomputable section

namespace Langlands.BaseChange

open Langlands.JacquetLanglands Matrix

universe u v

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
  {d m : ℕ} (b : Module.Basis (Fin d) F E)

variable (τ : Fin d → E ≃ₐ[F] E)

private theorem isUnit_embeddingMatrix (hτ : Function.Injective τ) :
    IsUnit (Matrix.of (fun i j => τ i (b j)) : Matrix (Fin d) (Fin d) E) := by
  let ev : (E →ₗ[F] E) ≃ₗ[E] (Fin d → E) := (b.constr E).symm
  let t (i : Fin d) : E →ₐ[F] E := (τ i).toAlgHom
  have ht : Function.Injective t := fun _ _ h => hτ (AlgEquiv.coe_toAlgHom_injective h)
  have hlin := (linearIndependent_algHom_toLinearMap F E E).comp t ht
  exact Matrix.linearIndependent_row_iff_isUnit.mp
    (hlin.map' ev.toLinearMap (LinearMap.ker_eq_bot.mpr ev.injective))

private theorem embeddingMatrix_mul_leftMulMatrix (x : E) :
    (Matrix.of (fun i j => τ i (b j)) : Matrix (Fin d) (Fin d) E) *
      (Algebra.leftMulMatrix b x).map (algebraMap F E) =
    Matrix.diagonal (fun i => τ i x) * Matrix.of (fun i j => τ i (b j)) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Matrix.diagonal_mul]
  simp only [Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  calc
    ∑ k, τ i (b k) * algebraMap F E (b.repr (x * b j) k) =
        τ i (∑ k, b.repr (x * b j) k • b k) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Algebra.smul_def, map_mul (τ i), AlgEquiv.commutes, mul_comm]
    _ = _ := by rw [b.sum_repr, map_mul]

/-- The embedding matrix diagonalizes each multiplication matrix after extending scalars. -/
theorem exists_conj_leftMulMatrix_diagonal (hτ : Function.Injective τ) (a : Eˣ) :
    ∃ q : GeneralLinear d E,
      q⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap F E)
        (Units.map (Algebra.leftMulMatrix b).toMonoidHom a) * q =
        GeneralLinear.Iwasawa.diagonalUnits (fun i => Units.map (τ i).toMonoidHom a) := by
  obtain ⟨U, hU⟩ := isUnit_embeddingMatrix b τ hτ
  have hInter : U.val * (Algebra.leftMulMatrix b (a : E)).map (algebraMap F E) =
      Matrix.diagonal (fun i => τ i (a : E)) * U.val := by
    rw [hU]
    exact embeddingMatrix_mul_leftMulMatrix b τ (a : E)
  refine ⟨U⁻¹, Units.ext ?_⟩
  change U⁻¹⁻¹.val * (Algebra.leftMulMatrix b (a : E)).map (algebraMap F E) * U⁻¹.val =
    Matrix.diagonal (fun i => τ i (a : E))
  rw [inv_inv, hInter, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

/-- After scalar extension, the characteristic polynomial of restriction of scalars is
the product of the characteristic polynomials for the distinct field embeddings. -/
theorem charpoly_restrictionMatrixAlgHom_eq_prod (hτ : Function.Injective τ)
    (A : Matrix (Fin m) (Fin m) E) :
    (restrictionMatrixAlgHom b m A).charpoly.map (algebraMap F E) =
      ∏ j, (A.map (τ j).toRingHom).charpoly := by
  classical
  let U : Matrix (Fin d) (Fin d) E := Matrix.of fun i j => τ i (b j)
  let C := Matrix.compAlgEquiv (Fin m) (Fin d) E E
  let S := Matrix.scalar (Fin m) U
  let P := A.map (fun x => (Algebra.leftMulMatrix b x).map (algebraMap F E))
  let Q := A.map (fun x => Matrix.diagonal (fun j => τ j x))
  let e : Fin m × Fin d ≃ Fin (m * d) := finProdFinEquiv
  have hP : (restrictionMatrixAlgHom b m A).map (algebraMap F E) = Matrix.reindex e e (C P) := rfl
  have hQ : C Q = Matrix.blockDiagonal (fun j => A.map (τ j).toRingHom) := by
    apply Matrix.ext
    rintro ⟨i, k⟩ ⟨j, l⟩
    rfl
  have hSU : IsUnit (C S) := (isUnit_embeddingMatrix b τ hτ).map
    (C.toAlgHom.toRingHom.comp (Matrix.scalar (Fin m)))
  have hComm : S * P = Q * S := by
    apply Matrix.ext
    intro i j
    change (Matrix.diagonal (fun _ : Fin m => U) * P) i j =
      (Q * Matrix.diagonal (fun _ : Fin m => U)) i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact embeddingMatrix_mul_leftMulMatrix b τ (A i j)
  have hC : (C Q).charpoly = (C P).charpoly := by
    apply Matrix.charpoly_eq_of_mul_eq_mul ((Matrix.isUnit_iff_isUnit_det _).mp hSU).ne_zero
    rw [← map_mul, ← map_mul, hComm]
  rw [← Matrix.charpoly_map, hP, Matrix.charpoly_reindex, ← hC, hQ, CentralSimple.charpoly_blockDiagonal]

/-- The first `d` powers of a generator of a cyclic algebra of degree `d` are distinct. -/
theorem cyclicPowers_injective {σ : E ≃ₐ[F] E} (h : IsCyclicAlgebra σ d) :
    Function.Injective (fun i : Fin d => σ ^ i.val) := by
  intro i j hij
  apply Fin.ext
  have hi : i.val < orderOf σ := h.2.2.2.1.symm ▸ i.isLt
  have hj : j.val < orderOf σ := h.2.2.2.1.symm ▸ j.isLt
  exact pow_injOn_Iio_orderOf (x := σ) hi hj hij

/-- When restriction is regular semisimple, the Galois-conjugate characteristic
polynomials are separable and pairwise coprime. -/
theorem separable_charpoly_entrywiseAut_of_regular_restriction {σ : E ≃ₐ[F] E}
    (hσ : IsCyclicAlgebra σ d) (γ : GeneralLinear m E)
    (hγ : IsRegularSemisimple (restrictionEmbedding b m γ)) :
    (∀ i : Fin d, IsRegularSemisimple (entrywiseAut (σ ^ i.val) m γ)) ∧
      Pairwise (fun i j : Fin d => IsCoprime
        (entrywiseAut (σ ^ i.val) m γ).val.charpoly (entrywiseAut (σ ^ j.val) m γ).val.charpoly) := by
  classical
  let P (i : Fin d) := (entrywiseAut (σ ^ i.val) m γ).val.charpoly
  have hProd : (restrictionMatrixAlgHom b m γ.val).charpoly.map (algebraMap F E) = ∏ i, P i :=
    charpoly_restrictionMatrixAlgHom_eq_prod b (fun i => σ ^ i.val) (cyclicPowers_injective hσ) γ.val
  have hSep : (∏ i, P i).Separable := by
    rw [← hProd]
    exact (show (restrictionMatrixAlgHom b m γ.val).charpoly.Separable from hγ).map
  refine ⟨fun i => hSep.of_dvd (Finset.dvd_prod_of_mem P (Finset.mem_univ i)), ?_⟩
  intro i j hij
  have hDvd : P i * P j ∣ ∏ k, P k := by
    simpa only [Finset.prod_pair hij] using
      Finset.prod_dvd_prod_of_subset {i, j} Finset.univ P (Finset.subset_univ _)
  exact (hSep.of_dvd hDvd).isCoprime

/-- The nonvanishing needed for the second induction transfer factor. -/
theorem cyclicResultantProduct_ne_zero_of_regular_restriction {σ : E ≃ₐ[F] E}
    (hσ : IsCyclicAlgebra σ d) (γ : GeneralLinear m E)
    (hγ : IsRegularSemisimple (restrictionEmbedding b m γ)) :
    cyclicResultantProduct σ d γ ≠ 0 := by
  have hCop := (separable_charpoly_entrywiseAut_of_regular_restriction b hσ γ hγ).2
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact Polynomial.resultant_ne_zero _ _ (hCop (Finset.mem_Ioi.mp hj).ne)

/-- The cyclic characteristic-polynomial factorization and its regularity consequences. -/
def CyclicInductionSpectrumStatement : Prop :=
  ∀ (F : Type u) [Field F] (E : Type v) [Field E] [Algebra F E] (d m : ℕ)
    (b : Module.Basis (Fin d) F E) (σ : E ≃ₐ[F] E), IsCyclicAlgebra σ d →
    ∀ γ : GeneralLinear m E,
      (restrictionEmbedding b m γ).val.charpoly.map (algebraMap F E) =
        (∏ i : Fin d, (entrywiseAut (σ ^ i.val) m γ).val.charpoly) ∧
      (IsRegularSemisimple (restrictionEmbedding b m γ) →
        (∀ i : Fin d, IsRegularSemisimple (entrywiseAut (σ ^ i.val) m γ)) ∧
        cyclicResultantProduct σ d γ ≠ 0)

theorem cyclicInductionSpectrum : CyclicInductionSpectrumStatement.{u, v} := by
  intro F _ E _ _ d m b σ hσ γ
  refine ⟨charpoly_restrictionMatrixAlgHom_eq_prod b (fun i => σ ^ i.val)
      (cyclicPowers_injective hσ) γ.val, ?_⟩
  intro hγ
  exact ⟨(separable_charpoly_entrywiseAut_of_regular_restriction b hσ γ hγ).1,
    cyclicResultantProduct_ne_zero_of_regular_restriction b hσ γ hγ⟩

end Langlands.BaseChange
