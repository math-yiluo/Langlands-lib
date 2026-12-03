import Langlands.BaseChange.CyclicInductionRestriction
import Langlands.BaseChange.CyclicNormDeterminant
import Langlands.Algebra.SeparableTensorProof
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Langlands.Algebra.ReducedNormSubfield

/-! # The characteristic polynomial of cyclic restriction of scalars -/

noncomputable section

namespace Langlands.BaseChange

open Matrix Langlands.JacquetLanglands
open scoped TensorProduct

universe u v

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
variable {σ : E ≃ₐ[F] E} {d m : ℕ}

private def cyclicEmbeddings (h : IsCyclicAlgebra σ d) : Fin d ≃ (E ≃ₐ[F] E) := by
  classical
  let : FiniteDimensional F E := h.1
  let : IsGalois F E := h.isGalois
  let f : Fin d → E ≃ₐ[F] E := fun i => σ ^ (i : ℕ)
  have hinj : Function.Injective f := by
    intro i j hij
    exact Fin.ext (pow_injOn_Iio_orderOf (x := σ)
      (h.2.2.2.1.symm ▸ i.isLt) (h.2.2.2.1.symm ▸ j.isLt) hij)
  have hcard : Fintype.card (Fin d) = Fintype.card (E ≃ₐ[F] E) := by
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, h.2.1]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩)

/-- The extension of the restricted column space to `E` has one block of columns for
each Galois embedding, ordered by the powers of the cyclic generator. -/
def cyclicRestrictionCoordinates (h : IsCyclicAlgebra σ d) (m : ℕ) :
    E ⊗[F] (Fin m → E) ≃ₗ[E] (Fin m × Fin d → E) := by
  let : FiniteDimensional F E := h.1
  let : IsGalois F E := h.isGalois
  let e := AlgEquiv.ofBijective (Algebra.SeparableTensor.embeddingEvaluation F E E)
    (Algebra.SeparableTensor.embeddingEvaluationStatement F E E
      (Normal.splits (inferInstance : Normal F E)))
  let t := (cyclicEmbeddings h).trans (Algebra.IsAlgebraic.algEquivEquivAlgHom F E).toEquiv
  let reorder : (Fin m → (E →ₐ[F] E) → E) ≃ₗ[E] (Fin m × Fin d → E) :=
    { toFun := fun x ij => x ij.1 (t ij.2)
      invFun := fun x j a => x (j, t.symm a)
      left_inv := fun x => by funext j a; simp only [t.apply_symm_apply]
      right_inv := fun x => by funext ij; simp only [t.symm_apply_apply]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (TensorProduct.piRight F E E (fun _ : Fin m => E)).trans
    ((LinearEquiv.piCongrRight (fun _ : Fin m => e.toLinearEquiv)).trans reorder)

@[simp]
theorem cyclicRestrictionCoordinates_tmul (h : IsCyclicAlgebra σ d)
    (a : E) (x : Fin m → E) (j : Fin m) (i : Fin d) :
    cyclicRestrictionCoordinates h m (a ⊗ₜ x) (j, i) = a * (σ ^ (i : ℕ)) (x j) := rfl

private theorem toLin'_blockDiagonal_apply {K : Type*} [Field K]
    (A : Fin d → Matrix (Fin m) (Fin m) K) (x : Fin m × Fin d → K)
    (j : Fin m) (i : Fin d) :
    Matrix.toLin' (Matrix.blockDiagonal A) x (j, i) =
      Matrix.toLin' (A i) (fun k => x (k, i)) j := by
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply, ite_mul, zero_mul]
  simp

/-- Over `E`, the characteristic polynomial of a restricted matrix factors into the
characteristic polynomials of its entrywise Galois conjugates. -/
theorem charpoly_restrictionMatrixAlgHom (h : IsCyclicAlgebra σ d)
    (b : Module.Basis (Fin d) F E) (A : Matrix (Fin m) (Fin m) E) :
    (restrictionMatrixAlgHom b m A).charpoly.map (algebraMap F E) =
      ∏ i : Fin d, (A.map ((σ ^ (i : ℕ)) : E ≃ₐ[F] E)).charpoly := by
  let : FiniteDimensional F E := h.1
  let : FiniteDimensional F (Fin m → E) := FiniteDimensional.trans F E (Fin m → E)
  let L : Module.End F (Fin m → E) := (Matrix.toLin' A).restrictScalars F
  let e := cyclicRestrictionCoordinates h m
  let B : Fin d → Matrix (Fin m) (Fin m) E := fun i => A.map ((σ ^ (i : ℕ)) : E ≃ₐ[F] E)
  have hintertwine (z : E ⊗[F] (Fin m → E)) :
      e (L.baseChange E z) = Matrix.toLin' (Matrix.blockDiagonal B) (e z) := by
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul a x =>
      ext ⟨j, i⟩ : 1
      rw [LinearMap.baseChange_tmul, toLin'_blockDiagonal_apply]
      change a * (σ ^ (i : ℕ)) ((A *ᵥ x) j) =
        ((B i) *ᵥ fun k => a * (σ ^ (i : ℕ)) (x k)) j
      simp only [B, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  have hconj : e.conj (L.baseChange E) = Matrix.toLin' (Matrix.blockDiagonal B) := by
    apply LinearMap.ext
    intro z
    simpa only [LinearEquiv.conj_apply_apply, LinearEquiv.apply_symm_apply] using
      hintertwine (e.symm z)
  rw [restrictionMatrixAlgHom_eq_toMatrix]
  change ((LinearMap.toMatrix _ _ L).charpoly.map (algebraMap F E)) = _
  rw [LinearMap.charpoly_toMatrix, ← LinearMap.charpoly_baseChange,
    ← LinearEquiv.charpoly_conj e, hconj, Matrix.charpoly_toLin', CentralSimple.charpoly_blockDiagonal]

/-- A matrix regular semisimple after restriction of scalars is already regular
semisimple over its coefficient field. -/
theorem isRegularSemisimple_of_restrictionEmbedding (h : IsCyclicAlgebra σ d)
    (b : Module.Basis (Fin d) F E) {γ : GeneralLinear m E}
    (hγ : IsRegularSemisimple (restrictionEmbedding b m γ)) : IsRegularSemisimple γ := by
  have hs : ((restrictionMatrixAlgHom b m γ.val).charpoly.map (algebraMap F E)).Separable :=
    (show (restrictionMatrixAlgHom b m γ.val).charpoly.Separable from hγ).map
  rw [charpoly_restrictionMatrixAlgHom h] at hs
  let i : Fin d := ⟨0, h.pos⟩
  have hf := hs.of_dvd (Finset.dvd_prod_of_mem
    (fun j : Fin d => (γ.val.map ((σ ^ (j : ℕ)) : E ≃ₐ[F] E)).charpoly) (Finset.mem_univ i))
  change (γ.val.map ((σ ^ (0 : ℕ)) : E ≃ₐ[F] E)).charpoly.Separable at hf
  have hmap : γ.val.map ((σ ^ (0 : ℕ)) : E ≃ₐ[F] E) = γ.val := by
    ext j k : 1
    simp
  rwa [hmap] at hf

end Langlands.BaseChange
