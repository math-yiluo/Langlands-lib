import Mathlib.Data.Matrix.Composition
import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Matrices over a quadratic extension as block matrices over the base field

For a field extension `L/F` with an `F`-basis `β` of `L` indexed by `Fin 2`, a `d × d` matrix
over `L` is realized as a `(d × 2) × (d × 2)` matrix over `F` by replacing every entry by its
left multiplication matrix in `β` (`realize`). The image is the commutant of the realized scalar
matrices of `β 0` and `β 1`. For a separable extension, an automorphism `σ` of `L/F`
and a matrix `J` over `F`, the
realization carries the sesquilinear isometry condition `gᵀ J σ(g) = J` to the bilinear isometry
condition for the Gram matrix `J ⊗ T` over `F`, where `T k l = Tr_{L/F}(β k * σ (β l))`: this is
the Gram matrix of the trace of the form `(x, y) ↦ xᵀ J σ(y)`. The equivalence uses that the
trace form of a separable extension is nondegenerate.
-/

noncomputable section

open scoped Matrix Kronecker

namespace Langlands.Global.UnitaryMatrixModel

variable {F : Type*} [Field F] {L : Type*} [Field L] [Algebra F L]
  (β : Module.Basis (Fin 2) F L) (d : ℕ)

/-- The realization of a `d × d` matrix over `L` as a `(d × 2) × (d × 2)` matrix over `F`: the
entry `(i, k), (j, l)` is the entry `k, l` of the left multiplication matrix of `X i j` in the
basis `β`. -/
def realize : Matrix (Fin d) (Fin d) L →ₐ[F] Matrix (Fin d × Fin 2) (Fin d × Fin 2) F :=
  (Matrix.compAlgEquiv (Fin d) (Fin 2) F F).toAlgHom.comp (Algebra.leftMulMatrix β).mapMatrix

variable {β d}

theorem realize_apply (X : Matrix (Fin d) (Fin d) L) (i : Fin d) (k : Fin 2) (j : Fin d)
    (l : Fin 2) : realize β d X (i, k) (j, l) = Algebra.leftMulMatrix β (X i j) k l := rfl

theorem realize_eq_comp (X : Matrix (Fin d) (Fin d) L) :
    realize β d X = Matrix.comp _ _ _ _ F (X.map (Algebra.leftMulMatrix β)) := rfl

theorem realize_injective : Function.Injective (realize β d) := by
  intro X Y h
  ext i j
  apply Algebra.leftMulMatrix_injective β
  ext k l
  exact congrFun (congrFun h (i, k)) (j, l)

theorem comp_mul (A B : Matrix (Fin d) (Fin d) (Matrix (Fin 2) (Fin 2) F)) :
    Matrix.comp _ _ _ _ F A * Matrix.comp _ _ _ _ F B = Matrix.comp _ _ _ _ F (A * B) := by
  rw [← Matrix.compRingEquiv_apply, ← Matrix.compRingEquiv_apply, ← Matrix.compRingEquiv_apply,
    map_mul]

theorem one_kronecker_eq_comp (Q : Matrix (Fin 2) (Fin 2) F) :
    (1 : Matrix (Fin d) (Fin d) F) ⊗ₖ Q =
      Matrix.comp _ _ _ _ F (Matrix.diagonal fun _ => Q) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [Matrix.kroneckerMap_apply, Matrix.comp_apply]
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

theorem kronecker_eq_comp (J : Matrix (Fin d) (Fin d) F) (T : Matrix (Fin 2) (Fin 2) F) :
    J ⊗ₖ T = Matrix.comp _ _ _ _ F (Matrix.of fun i j => J i j • T) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.kroneckerMap_apply, Matrix.comp_apply]

theorem realize_scalar (a : L) :
    realize β d (Matrix.scalar (Fin d) a) =
      (1 : Matrix (Fin d) (Fin d) F) ⊗ₖ Algebra.leftMulMatrix β a := by
  rw [one_kronecker_eq_comp, realize_eq_comp]
  congr 1
  ext i j : 2
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- A matrix over `F` commuting with the left multiplication matrices of both basis vectors is
the left multiplication matrix of an element of `L`. -/
theorem exists_leftMulMatrix_eq (Q : Matrix (Fin 2) (Fin 2) F)
    (hQ : ∀ k, Q * Algebra.leftMulMatrix β (β k) = Algebra.leftMulMatrix β (β k) * Q) :
    ∃ q : L, Algebra.leftMulMatrix β q = Q := by
  have hall : ∀ a : L, Q * Algebra.leftMulMatrix β a = Algebra.leftMulMatrix β a * Q := by
    intro a
    rw [← β.sum_repr a, map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, hQ k]
  set f := Matrix.toLin β β Q with hfdef
  have hf : ∀ a x : L, f (a * x) = a * f x := by
    intro a x
    have h := congrArg (Matrix.toLin β β) (hall a)
    rw [Matrix.toLin_mul β β β, Matrix.toLin_mul β β β, Algebra.leftMulMatrix_apply,
      Matrix.toLin_toMatrix] at h
    exact LinearMap.congr_fun h x
  refine ⟨f 1, ?_⟩
  rw [Algebra.leftMulMatrix_apply, ← LinearMap.toMatrix_toLin β β Q]
  congr 1
  ext x
  change f 1 * x = f x
  rw [mul_comm, ← hf x 1, mul_one]

/-- The realizations are exactly the matrices commuting with the realized scalar matrices of
the basis vectors. -/
theorem exists_realize_eq_iff (M : Matrix (Fin d × Fin 2) (Fin d × Fin 2) F) :
    (∃ X, realize β d X = M) ↔ ∀ k, M * realize β d (Matrix.scalar (Fin d) (β k)) =
      realize β d (Matrix.scalar (Fin d) (β k)) * M := by
  constructor
  · rintro ⟨X, rfl⟩ k
    rw [← map_mul, ← map_mul,
      (Matrix.scalar_commute (β k) (fun _ => Commute.all _ _) X).eq]
  · intro hM
    set Mb := (Matrix.comp _ _ _ _ F).symm M with hMb
    have hM' : M = Matrix.comp _ _ _ _ F Mb := by rw [hMb, Equiv.apply_symm_apply]
    have hblock : ∀ i j, ∃ q, Algebra.leftMulMatrix β q = Mb i j := by
      intro i j
      apply exists_leftMulMatrix_eq
      intro k
      have h := hM k
      rw [realize_scalar, one_kronecker_eq_comp, hM', comp_mul, comp_mul,
        (Matrix.comp _ _ _ _ F).injective.eq_iff] at h
      have h' := congrFun (congrFun h i) j
      rwa [Matrix.mul_diagonal, Matrix.diagonal_mul] at h'
    choose q hq using hblock
    refine ⟨Matrix.of q, ?_⟩
    rw [hM', realize_eq_comp]
    congr 1
    ext i j : 2
    rw [Matrix.map_apply, Matrix.of_apply, hq i j]

/-- Two realizations agree on the block of `(x, y)` exactly when the matrices agree at
`(x, y)`. -/
theorem realize_block_eq_iff (X Y : Matrix (Fin d) (Fin d) L) (x y : Fin d) :
    (∀ k l, realize β d X (x, k) (y, l) = realize β d Y (x, k) (y, l)) ↔ X x y = Y x y := by
  constructor
  · intro h
    apply Algebra.leftMulMatrix_injective β
    ext k l
    exact h k l
  · intro h k l
    rw [realize_apply, realize_apply, h]

variable (β d) in
/-- An explicit left inverse of `realize`: the entry `(i, j)` is `Σ_{k, l} c_l M_{(i,k),(j,l)} β k`,
where `c` are the coordinates of `1` in `β`. -/
def unrealize (M : Matrix (Fin d × Fin 2) (Fin d × Fin 2) F) : Matrix (Fin d) (Fin d) L :=
  Matrix.of fun i j => ∑ k, ∑ l, algebraMap F L (β.repr 1 l * M (i, k) (j, l)) * β k

theorem unrealize_realize (X : Matrix (Fin d) (Fin d) L) : unrealize β d (realize β d X) = X := by
  refine Matrix.ext fun i j => ?_
  have h : ∀ l, ∑ k, algebraMap F L (β.repr 1 l * realize β d X (i, k) (j, l)) * β k =
      β.repr 1 l • (X i j * β l) := by
    intro l
    conv_rhs => rw [← β.sum_repr (X i j * β l), Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [realize_apply, Algebra.leftMulMatrix_eq_repr_mul, map_mul, mul_assoc, ← Algebra.smul_def,
      ← Algebra.smul_def, smul_smul]
  rw [unrealize, Matrix.of_apply, Finset.sum_comm, Finset.sum_congr rfl fun l _ => h l]
  simp_rw [← mul_smul_comm, ← Finset.mul_sum, β.sum_repr, mul_one]

/-- A matrix commuting with the realized scalar matrices of `β` is the realization of its
`unrealize`. -/
theorem realize_unrealize (M : Matrix (Fin d × Fin 2) (Fin d × Fin 2) F)
    (hM : ∀ k, M * realize β d (Matrix.scalar (Fin d) (β k)) =
      realize β d (Matrix.scalar (Fin d) (β k)) * M) :
    realize β d (unrealize β d M) = M := by
  obtain ⟨X, rfl⟩ := (exists_realize_eq_iff M).2 hM
  rw [unrealize_realize]

section Hermitian

variable (β) (σ : L ≃ₐ[F] L)

/-- The Gram matrix `T k l = Tr_{L/F}(β k * σ (β l))` of the trace of the form
`(x, y) ↦ x σ(y)` on `L` in the basis `β`. -/
def traceGram : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun k l => Algebra.trace F L (β k * σ (β l))

variable {β}

theorem sum_repr_mul_trace (x y : L) :
    ∑ m, β.repr x m * Algebra.trace F L (β m * y) = Algebra.trace F L (x * y) := by
  conv_rhs => rw [← β.sum_repr x]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_mul_assoc, LinearMap.map_smul, smul_eq_mul]

/-- Left multiplication is self-adjoint for the trace pairing. -/
theorem leftMulMatrix_transpose_mul_traceMatrix (a : L) :
    (Algebra.leftMulMatrix β a)ᵀ * Algebra.traceMatrix F β =
      Algebra.traceMatrix F β * Algebra.leftMulMatrix β a := by
  ext k l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Algebra.traceMatrix_apply,
    Algebra.traceForm_apply, Algebra.leftMulMatrix_eq_repr_mul]
  calc ∑ m, β.repr (a * β k) m * Algebra.trace F L (β m * β l)
      = Algebra.trace F L (a * β k * β l) := sum_repr_mul_trace _ _
    _ = Algebra.trace F L (a * β l * β k) := by rw [mul_right_comm]
    _ = ∑ m, β.repr (a * β l) m * Algebra.trace F L (β m * β k) :=
        (sum_repr_mul_trace _ _).symm
    _ = ∑ m, Algebra.trace F L (β k * β m) * β.repr (a * β l) m := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_comm, mul_comm (β m)]

/-- Conjugating left multiplication by `z` with `σ` gives left multiplication by `σ z`. -/
theorem toMatrix_mul_leftMulMatrix (z : L) :
    LinearMap.toMatrix β β σ.toLinearMap * Algebra.leftMulMatrix β z =
      Algebra.leftMulMatrix β (σ z) * LinearMap.toMatrix β β σ.toLinearMap := by
  rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply, ← LinearMap.toMatrix_comp,
    ← LinearMap.toMatrix_comp]
  congr 1
  ext x
  simp

theorem traceGram_eq :
    traceGram β σ = Algebra.traceMatrix F β * LinearMap.toMatrix β β σ.toLinearMap := by
  ext k l
  simp only [traceGram, Matrix.of_apply, Matrix.mul_apply, Algebra.traceMatrix_apply,
    Algebra.traceForm_apply, LinearMap.toMatrix_apply, AlgEquiv.toLinearMap_apply]
  rw [mul_comm (β k), ← sum_repr_mul_trace]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_comm, mul_comm (β m)]

theorem isUnit_toMatrix : IsUnit (LinearMap.toMatrix β β σ.toLinearMap) := by
  refine ⟨⟨LinearMap.toMatrix β β σ.toLinearMap, LinearMap.toMatrix β β σ.symm.toLinearMap,
    ?_, ?_⟩, rfl⟩ <;>
  · rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id β]
    congr 1
    ext x
    simp

theorem isUnit_traceMatrix [Algebra.IsSeparable F L] : IsUnit (Algebra.traceMatrix F β) := by
  rw [Matrix.isUnit_iff_isUnit_det, Algebra.traceMatrix_of_basis]
  exact isUnit_iff_ne_zero.mpr (det_traceForm_ne_zero β)

theorem block_identity (a z : L) (r : F) :
    (Algebra.leftMulMatrix β a)ᵀ * (r • traceGram β σ) * Algebra.leftMulMatrix β z =
      Algebra.traceMatrix F β * (Algebra.leftMulMatrix β a *
        Algebra.leftMulMatrix β (algebraMap F L r) * Algebra.leftMulMatrix β (σ z)) *
          LinearMap.toMatrix β β σ.toLinearMap := by
  have hr : Algebra.leftMulMatrix β (algebraMap F L r) = r • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  rw [hr]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  refine congrArg (fun X : Matrix (Fin 2) (Fin 2) F => r • X) ?_
  rw [traceGram_eq, ← Matrix.mul_assoc _ (Algebra.traceMatrix F β),
    leftMulMatrix_transpose_mul_traceMatrix]
  simp only [Matrix.mul_assoc, toMatrix_mul_leftMulMatrix]

variable (J : Matrix (Fin d) (Fin d) F)

theorem realize_transpose_mul_gram_mul_realize (g : Matrix (Fin d) (Fin d) L) :
    (realize β d g)ᵀ * (J ⊗ₖ traceGram β σ) * realize β d g =
      Matrix.comp _ _ _ _ F ((gᵀ * J.map (algebraMap F L) * g.map σ).map fun z =>
        Algebra.traceMatrix F β * Algebra.leftMulMatrix β z *
          LinearMap.toMatrix β β σ.toLinearMap) := by
  rw [realize_eq_comp, Matrix.transpose_comp, kronecker_eq_comp, comp_mul, comp_mul]
  congr 1
  ext i j : 1
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply,
    map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro m _
  refine Finset.sum_congr rfl ?_
  intro m' _
  rw [block_identity]

theorem gram_eq_comp :
    J ⊗ₖ traceGram β σ = Matrix.comp _ _ _ _ F ((J.map (algebraMap F L)).map fun z =>
      Algebra.traceMatrix F β * Algebra.leftMulMatrix β z *
        LinearMap.toMatrix β β σ.toLinearMap) := by
  rw [kronecker_eq_comp]
  congr 1
  ext i j : 2
  rw [Matrix.of_apply, Matrix.map_apply, Matrix.map_apply, AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, traceGram_eq]

/-- The realization carries the isometries of the sesquilinear form `(x, y) ↦ xᵀ J σ(y)` over
`L` to the isometries of the bilinear form with Gram matrix `J ⊗ T` over `F`. -/
theorem realize_isometry_iff [Algebra.IsSeparable F L] (g : Matrix (Fin d) (Fin d) L) :
    (realize β d g)ᵀ * (J ⊗ₖ traceGram β σ) * realize β d g = J ⊗ₖ traceGram β σ ↔
      gᵀ * J.map (algebraMap F L) * g.map σ = J.map (algebraMap F L) := by
  rw [realize_transpose_mul_gram_mul_realize, gram_eq_comp, (Matrix.comp _ _ _ _ F).injective.eq_iff]
  constructor
  · intro h
    ext i j
    have h' := congrFun (congrFun h i) j
    simp only [Matrix.map_apply] at h'
    exact Algebra.leftMulMatrix_injective β
      ((isUnit_traceMatrix (β := β)).mul_left_cancel ((isUnit_toMatrix σ).mul_right_cancel h'))
  · intro h
    rw [h]

end Hermitian

end Langlands.Global.UnitaryMatrixModel
