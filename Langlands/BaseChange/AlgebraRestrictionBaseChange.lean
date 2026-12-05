import Langlands.BaseChange.CyclicInductionAlgebraMatching
import Langlands.BaseChange.RegularCommutantBaseChange

/-!
# The restriction-of-scalars embedding under extension of the coefficients

Let `K` be a field, `L` a commutative `K`-algebra with a `K`-basis `b` indexed by `Fin d`, and
`A` a commutative `K`-algebra. The basis `b.baseChange A` (the vectors `1 ⊗ b k`) of
`A ⊗[K] L` over `A` defines `algebraRestrictionMatrixAlgHom (b.baseChange A) m`, the embedding
`M_m(A ⊗ L) → M_{md}(A)`. This file proves:

* the entry formula of `algebraRestrictionMatrixAlgHom` (`algebraRestrictionMatrixAlgHom_apply`);
* naturality in `A`: a `K`-algebra map `ρ : A → B` applied entrywise commutes with the
  embeddings (`algebraRestrictionMatrixAlgHom_baseChange_map`, and
  `algebraRestrictionEmbedding_baseChange_map` on invertible matrices);
* compatibility with `L → A ⊗ L` (`algebraRestrictionMatrixAlgHom_baseChange_includeRight`);
* for a matrix `x` over `L` whose image `ι_b(x)` has separable characteristic polynomial, every
  matrix over `A` commuting with the image of `ι_b(x)` lies in the image of
  `M_m(A ⊗ L)` (`mem_range_of_commute_restriction_baseChange`).

See `AlgebraRestrictionBaseChange.md`.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.BaseChange

universe u v w

variable {K : Type u} [Field K] {L : Type v} [CommRing L] [Algebra K L] {d : ℕ}
  (b : Module.Basis (Fin d) K L) (m : ℕ)

/-- The entries of `algebraRestrictionMatrixAlgHom`: the block of index `(i, j)` is the matrix of
multiplication by the entry `X i j`. -/
theorem algebraRestrictionMatrixAlgHom_apply {F : Type*} [CommRing F] {E : Type*} [CommRing E]
    [Algebra F E] (c : Module.Basis (Fin d) F E) (X : Matrix (Fin m) (Fin m) E)
    (i j : Fin m) (k k' : Fin d) :
    algebraRestrictionMatrixAlgHom c m X (finProdFinEquiv (i, k)) (finProdFinEquiv (j, k')) =
      Algebra.leftMulMatrix c (X i j) k k' := by
  simp [algebraRestrictionMatrixAlgHom]

/-- Two matrices indexed by `Fin (m * d)` agree when they agree on the product indices. -/
theorem matrix_ext_finProdFin {R : Type*} {M N : Matrix (Fin (m * d)) (Fin (m * d)) R}
    (h : ∀ (i j : Fin m) (k k' : Fin d),
      M (finProdFinEquiv (i, k)) (finProdFinEquiv (j, k')) =
        N (finProdFinEquiv (i, k)) (finProdFinEquiv (j, k'))) : M = N := by
  ext p q
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, k'⟩, rfl⟩ := finProdFinEquiv.surjective q
  exact h i j k k'

/-- The restriction embedding is injective. -/
theorem algebraRestrictionMatrixAlgHom_injective {F : Type*} [CommRing F] {E : Type*}
    [CommRing E] [Algebra F E] (c : Module.Basis (Fin d) F E) :
    Function.Injective (algebraRestrictionMatrixAlgHom c m) := by
  intro X Y h
  ext i j
  apply Algebra.leftMulMatrix_injective c
  ext k k'
  have := congrFun (congrFun h (finProdFinEquiv (i, k))) (finProdFinEquiv (j, k'))
  rwa [algebraRestrictionMatrixAlgHom_apply, algebraRestrictionMatrixAlgHom_apply] at this

variable {A : Type w} [CommRing A] [Algebra K A] {B : Type*} [CommRing B] [Algebra K B]

theorem baseChange_repr_map (ρ : A →ₐ[K] B) (z : A ⊗[K] L) (k : Fin d) :
    (b.baseChange B).repr (Algebra.TensorProduct.map ρ (AlgHom.id K L) z) k =
      ρ ((b.baseChange A).repr z k) := by
  induction z using TensorProduct.inductionOn with
  | tmul a y =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Module.Basis.baseChange_repr_tmul,
      map_smul]
  | add z w hz hw => simp only [map_add, Finsupp.add_apply, hz, hw]

theorem leftMulMatrix_baseChange_map (ρ : A →ₐ[K] B) (e : A ⊗[K] L) :
    Algebra.leftMulMatrix (b.baseChange B) (Algebra.TensorProduct.map ρ (AlgHom.id K L) e) =
      (Algebra.leftMulMatrix (b.baseChange A) e).map ρ := by
  ext k k'
  rw [Algebra.leftMulMatrix_eq_repr_mul, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Module.Basis.baseChange_apply, Module.Basis.baseChange_apply, ← baseChange_repr_map b ρ]
  congr 2
  simp [map_mul]

/-- Naturality of the restriction embedding in the coefficient algebra. -/
theorem algebraRestrictionMatrixAlgHom_baseChange_map (ρ : A →ₐ[K] B)
    (X : Matrix (Fin m) (Fin m) (A ⊗[K] L)) :
    algebraRestrictionMatrixAlgHom (b.baseChange B) m
        (X.map (Algebra.TensorProduct.map ρ (AlgHom.id K L))) =
      (algebraRestrictionMatrixAlgHom (b.baseChange A) m X).map ρ := by
  apply matrix_ext_finProdFin m
  intro i j k k'
  rw [Matrix.map_apply, algebraRestrictionMatrixAlgHom_apply, algebraRestrictionMatrixAlgHom_apply,
    Matrix.map_apply, leftMulMatrix_baseChange_map, Matrix.map_apply]

/-- Naturality of the restriction embedding on invertible matrices. -/
theorem algebraRestrictionEmbedding_baseChange_map (ρ : A →ₐ[K] B)
    (X : GL (Fin m) (A ⊗[K] L)) :
    algebraRestrictionEmbedding (b.baseChange B) m
        (Matrix.GeneralLinearGroup.map
          (Algebra.TensorProduct.map ρ (AlgHom.id K L)).toRingHom X) =
      Matrix.GeneralLinearGroup.map ρ.toRingHom (algebraRestrictionEmbedding (b.baseChange A) m X) := by
  ext : 1
  exact algebraRestrictionMatrixAlgHom_baseChange_map b m ρ X.val

theorem leftMulMatrix_baseChange_includeRight (y : L) :
    Algebra.leftMulMatrix (b.baseChange A) (Algebra.TensorProduct.includeRight y) =
      (Algebra.leftMulMatrix b y).map (algebraMap K A) := by
  ext k k'
  rw [Algebra.leftMulMatrix_eq_repr_mul, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Module.Basis.baseChange_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, Module.Basis.baseChange_repr_tmul,
    Algebra.smul_def, mul_one]

/-- The restriction embedding over `A` of a matrix over `L` is the restriction embedding over
`K` followed by `K → A`. -/
theorem algebraRestrictionMatrixAlgHom_baseChange_includeRight
    (x : Matrix (Fin m) (Fin m) L) :
    algebraRestrictionMatrixAlgHom (b.baseChange A) m
        (x.map (Algebra.TensorProduct.includeRight : L →ₐ[K] A ⊗[K] L)) =
      (algebraRestrictionMatrixAlgHom b m x).map (algebraMap K A) := by
  apply matrix_ext_finProdFin m
  intro i j k k'
  rw [Matrix.map_apply, algebraRestrictionMatrixAlgHom_apply, algebraRestrictionMatrixAlgHom_apply,
    Matrix.map_apply, leftMulMatrix_baseChange_includeRight, Matrix.map_apply]

/-- If the image `ι_b(x)` of a matrix `x` over `L` has separable characteristic polynomial, every
matrix over a commutative `K`-algebra `A` commuting with the image of `ι_b(x)` in `M_{md}(A)` is
the image of a matrix over `A ⊗ L`, which is a polynomial in `x` with coefficients in `A`. -/
theorem mem_range_of_commute_restriction_baseChange (x : Matrix (Fin m) (Fin m) L)
    (hx : (algebraRestrictionMatrixAlgHom b m x).charpoly.Separable)
    (Y : Matrix (Fin (m * d)) (Fin (m * d)) A)
    (hY : Commute Y ((algebraRestrictionMatrixAlgHom b m x).map (algebraMap K A))) :
    ∃ c : Fin (m * d) → A,
      Y = algebraRestrictionMatrixAlgHom (b.baseChange A) m
        (∑ k : Fin (m * d), c k • (x ^ (k : ℕ)).map
          (Algebra.TensorProduct.includeRight : L →ₐ[K] A ⊗[K] L)) := by
  obtain ⟨c, hc⟩ := exists_eq_sum_pow_of_commute_map _ hx Y hY
  refine ⟨c, ?_⟩
  rw [hc, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, ← map_pow, ← algebraRestrictionMatrixAlgHom_baseChange_includeRight]

end Langlands.BaseChange
