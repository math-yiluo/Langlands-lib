import Langlands.Algebra.ScalarExtensionFactors
import Langlands.ClassFieldTheory.Local.CentralSimpleFullDegreeSubfield

/-! # Common subfields of paired factors and matrix factors over local fields -/

noncomputable section

open Module
open scoped TensorProduct

namespace Langlands.Algebra

universe u

variable {F : Type u} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {K : ι → Type u} [∀ i, Field (K i)] [∀ i, Algebra F (K i)] {d : ι → ℕ}
  {A : Type u} [Ring A] [Algebra F A]
  (c : Subalgebra.center F A ≃ₐ[F] Subalgebra.center F (MatrixProduct K d))
  {E : Type*} [Field E] [Algebra F E]

/-- If `A` becomes `∏ᵢ M_{dᵢ}(Kᵢ)` after scalar extension, compatibly with `c` on centers, and
`Kᵢ` is a nonarchimedean local field with `dᵢ ≠ 0`, then one field of degree `dᵢ` over `Kᵢ`
embeds both in the paired factor and in `M_{dᵢ}(Kᵢ)`. -/
theorem exists_common_subfield_pairedFactor [∀ i, FiniteDimensional F (K i)]
    (e : E ⊗[F] A ≃ₐ[E] E ⊗[F] MatrixProduct K d)
    (hc : ∀ z, (1 : E) ⊗ₜ[F] (c z : MatrixProduct K d) = e ((1 : E) ⊗ₜ[F] (z : A)))
    (i : ι) [NeZero (d i)] [ValuativeRel (K i)] [TopologicalSpace (K i)]
    [IsNonarchimedeanLocalField (K i)] :
    ∃ (T : Type u) (_ : Field T) (_ : Algebra (K i) T),
      finrank (K i) T = d i ∧ Nonempty (T →ₐ[K i] Matrix (Fin (d i)) (Fin (d i)) (K i)) ∧
        Nonempty (T →ₐ[K i] PairedFactor c i) := by
  have hfin : finrank (K i) (PairedFactor c i) = d i * d i := by
    rw [finrank_pairedFactor c e hc i, sq]
  have : FiniteDimensional (K i) (PairedFactor c i) :=
    Module.finite_of_finrank_pos (by rw [hfin]; exact Nat.mul_pos (NeZero.pos _) (NeZero.pos _))
  have : Algebra.IsCentral (K i) (PairedFactor c i) := isCentral_pairedFactor c i
  have : IsSimpleRing (PairedFactor c i) := isSimpleRing_pairedFactor c e hc i
  exact CentralSimple.exists_common_field_algHom_of_finrank (K i) (PairedFactor c i) hfin

variable {T : ι → Type u} [∀ i, Field (T i)] [∀ i, Algebra (K i) (T i)]
  [∀ i, Algebra F (T i)] [∀ i, IsScalarTower F (K i) (T i)]

/-- The product of factor embeddings `Tᵢ → PairedFactor c i`, followed by the inverse of the
factor decomposition of `A`. -/
def commonSubfieldToAlgebra (ιA : ∀ i, T i →ₐ[K i] PairedFactor c i) : (∀ i, T i) →ₐ[F] A :=
  (pairedFactorAlgEquiv c).symm.toAlgHom.comp (AlgHom.pi fun i => ((ιA i).restrictScalars F).comp (Pi.evalAlgHom F T i))

/-- The product of factor embeddings `Tᵢ → M_{dᵢ}(Kᵢ)`. -/
def commonSubfieldToMatrix (ιM : ∀ i, T i →ₐ[K i] Matrix (Fin (d i)) (Fin (d i)) (K i)) :
    (∀ i, T i) →ₐ[F] MatrixProduct K d :=
  AlgHom.pi fun i => ((ιM i).restrictScalars F).comp (Pi.evalAlgHom F T i)

theorem commonSubfieldToAlgebra_apply (ιA : ∀ i, T i →ₐ[K i] PairedFactor c i) (t : ∀ i, T i) :
    pairedFactorAlgEquiv c (commonSubfieldToAlgebra c ιA t) = fun i => ιA i (t i) := by
  change pairedFactorAlgEquiv c ((pairedFactorAlgEquiv c).symm _) = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

/-- The `j`-th paired component of `c⁻¹` of the central scalar supported at `i ≠ j` vanishes. -/
theorem pairedFactorRingEquiv_symm_matrixFactorScalar_of_ne {i j : ι} (hij : i ≠ j) (k : K i) :
    pairedFactorRingEquiv c (c.symm (matrixFactorScalar F i k) : A) j = 0 := by
  have h : (c.symm (matrixFactorScalar F i k) : A) =
      (c.symm (matrixFactorScalar F i k) : A) * pairedIdempotent c i := by
    rw [pairedIdempotent, ← Subalgebra.coe_mul, ← map_mul, ← matrixFactorScalar_mul, mul_one]
  rw [h, map_mul, Pi.mul_apply, pairedFactorRingEquiv_pairedIdempotent,
    Pi.single_eq_of_ne hij.symm, mul_zero]

/-- On the scalars `∏ᵢ Kᵢ ⊆ ∏ᵢ Tᵢ`, the embedding into `A` is `c⁻¹` of the corresponding central
element of the matrix product. -/
theorem commonSubfieldToAlgebra_algebraMap (ιA : ∀ i, T i →ₐ[K i] PairedFactor c i)
    (k : ∀ i, K i) :
    commonSubfieldToAlgebra c ιA (fun i => algebraMap (K i) (T i) (k i)) =
      (c.symm (∑ i, matrixFactorScalar F i (k i)) : A) := by
  apply (pairedFactorAlgEquiv c).injective
  rw [commonSubfieldToAlgebra_apply, pairedFactorAlgEquiv_apply]
  funext j
  rw [AlgHom.commutes, algebraMap_pairedFactor, pairedFactorScalar_apply, map_sum,
    AddSubmonoidClass.coe_finsetSum, map_sum, Finset.sum_apply,
    Finset.sum_eq_single j (fun i _ hij => pairedFactorRingEquiv_symm_matrixFactorScalar_of_ne c hij _)
      (fun h => absurd (Finset.mem_univ j) h)]

/-- On the scalars `∏ᵢ Kᵢ ⊆ ∏ᵢ Tᵢ`, the embedding into the matrix product is the corresponding
central element. -/
theorem commonSubfieldToMatrix_algebraMap
    (ιM : ∀ i, T i →ₐ[K i] Matrix (Fin (d i)) (Fin (d i)) (K i)) (k : ∀ i, K i) :
    commonSubfieldToMatrix (F := F) ιM (fun i => algebraMap (K i) (T i) (k i)) =
      ((∑ i, matrixFactorScalar F i (k i) : Subalgebra.center F (MatrixProduct K d)) :
        MatrixProduct K d) := by
  funext j
  simp [commonSubfieldToMatrix, matrixFactorScalar_val, Finset.sum_apply,
    Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]

end Langlands.Algebra
