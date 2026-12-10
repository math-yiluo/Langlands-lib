import Langlands.Representation.RealReductive.UnitaryEulerPoincare.SignModel

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.UnitaryEulerPoincare

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.Representation.GLHighestWeight
open Langlands.Archimedean
open scoped Matrix Kronecker

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## Kronecker products -/

section Kronecker

variable {ι : Type*}

theorem sub_kronecker_complex (A B C : Matrix ι ι ℂ) : (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [sub_mul]

theorem kronecker_sub_complex (A B C : Matrix ι ι ℂ) : A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [mul_sub]

/-- The commutator of two matrices of the form `A ⊗ 1 + 1 ⊗ B`. -/
theorem kronecker_sum_commutator [Fintype ι] [DecidableEq ι] (A B A' B' : Matrix ι ι ℂ) :
    (A ⊗ₖ 1 + 1 ⊗ₖ B) * (A' ⊗ₖ 1 + 1 ⊗ₖ B') - (A' ⊗ₖ 1 + 1 ⊗ₖ B') * (A ⊗ₖ 1 + 1 ⊗ₖ B) =
      (A * A' - A' * A) ⊗ₖ 1 + 1 ⊗ₖ (B * B' - B' * B) := by
  simp only [add_mul, mul_add, ← Matrix.mul_kronecker_mul, one_mul, mul_one,
    sub_kronecker_complex, kronecker_sub_complex]
  abel

/-- The pure tensor `u ⊗ v`. -/
def kronVec (u v : ι → ℂ) : ι × ι → ℂ := fun x => u x.1 * v x.2

theorem kronecker_mulVec_kronVec [Fintype ι] (A B : Matrix ι ι ℂ) (u v : ι → ℂ) :
    (A ⊗ₖ B) *ᵥ kronVec u v = kronVec (A *ᵥ u) (B *ᵥ v) := by
  ext ⟨i, j⟩
  simp only [Matrix.mulVec, dotProduct, kronVec, Matrix.kronecker_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem kronVec_smul_left (c : ℂ) (u v : ι → ℂ) : kronVec (c • u) v = c • kronVec u v := by
  ext x
  simp [kronVec, mul_assoc]

theorem kronVec_smul_right (c : ℂ) (u v : ι → ℂ) : kronVec u (c • v) = c • kronVec u v := by
  ext x
  simp only [kronVec, Pi.smul_apply, smul_eq_mul]
  ring

theorem kronVec_ne_zero {u v : ι → ℂ} (hu : u ≠ 0) (hv : v ≠ 0) : kronVec u v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  intro h
  have := congrFun h (i, j)
  simp only [kronVec, Pi.zero_apply, mul_eq_zero] at this hi hj
  tauto

/-- `A ↦ A ⊗ 1` as an algebra homomorphism. -/
def kronLeft [Fintype ι] [DecidableEq ι] : Matrix ι ι ℂ →ₐ[ℂ] Matrix (ι × ι) (ι × ι) ℂ where
  toFun A := A ⊗ₖ 1
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by
    change (A * B) ⊗ₖ (1 : Matrix ι ι ℂ) = A ⊗ₖ 1 * B ⊗ₖ 1
    rw [← Matrix.mul_kronecker_mul, mul_one]
  map_zero' := Matrix.zero_kronecker _
  map_add' A B := Matrix.add_kronecker _ _ _
  commutes' r := by
    change (algebraMap ℂ (Matrix ι ι ℂ) r) ⊗ₖ (1 : Matrix ι ι ℂ) = _
    simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker]

/-- `B ↦ 1 ⊗ B` as an algebra homomorphism. -/
def kronRight [Fintype ι] [DecidableEq ι] : Matrix ι ι ℂ →ₐ[ℂ] Matrix (ι × ι) (ι × ι) ℂ where
  toFun B := 1 ⊗ₖ B
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by
    change (1 : Matrix ι ι ℂ) ⊗ₖ (A * B) = 1 ⊗ₖ A * 1 ⊗ₖ B
    rw [← Matrix.mul_kronecker_mul, mul_one]
  map_zero' := Matrix.kronecker_zero _
  map_add' A B := Matrix.kronecker_add _ _ _
  commutes' r := by
    change (1 : Matrix ι ι ℂ) ⊗ₖ (algebraMap ℂ (Matrix ι ι ℂ) r) = _
    simp [Algebra.algebraMap_eq_smul_one, Matrix.kronecker_smul]

/-- A subalgebra containing every `A ⊗ 1` and every `1 ⊗ B` is everything. -/
theorem eq_top_of_kronecker_mem [Fintype ι] [DecidableEq ι] (S : Subalgebra ℂ (Matrix (ι × ι) (ι × ι) ℂ))
    (h1 : ∀ A : Matrix ι ι ℂ, A ⊗ₖ 1 ∈ S) (h2 : ∀ B : Matrix ι ι ℂ, 1 ⊗ₖ B ∈ S) : S = ⊤ := by
  refine eq_top_iff.mpr fun M _ => ?_
  rw [Matrix.matrix_eq_sum_single M]
  refine Subalgebra.sum_mem _ fun x _ => Subalgebra.sum_mem _ fun y _ => ?_
  have hs : Matrix.single x y (M x y) =
      M x y • (Matrix.single x.1 y.1 (1 : ℂ) ⊗ₖ 1 * 1 ⊗ₖ Matrix.single x.2 y.2 (1 : ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.single_kronecker_single, mul_one,
      Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs]
  exact Subalgebra.smul_mem _ (Subalgebra.mul_mem _ (h1 _) (h2 _)) _

/-- The swap of the two tensor factors. -/
def swapMatrix [DecidableEq ι] : Matrix (ι × ι) (ι × ι) ℂ := Matrix.of fun x y => if x = y.swap then 1 else 0

theorem swapMatrix_mul_apply [Fintype ι] [DecidableEq ι] (M : Matrix (ι × ι) (ι × ι) ℂ)
    (x y : ι × ι) : (swapMatrix * M : Matrix (ι × ι) (ι × ι) ℂ) x y = M x.swap y := by
  have h (z : ι × ι) : (x = z.swap) ↔ (z = x.swap) :=
    ⟨fun h => by rw [h, Prod.swap_swap], fun h => by rw [h, Prod.swap_swap]⟩
  simp only [Matrix.mul_apply, swapMatrix, Matrix.of_apply, ite_mul, one_mul, zero_mul, h]
  simp

theorem mul_swapMatrix_apply [Fintype ι] [DecidableEq ι] (M : Matrix (ι × ι) (ι × ι) ℂ)
    (x y : ι × ι) : (M * swapMatrix : Matrix (ι × ι) (ι × ι) ℂ) x y = M x y.swap := by
  simp only [Matrix.mul_apply, swapMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  simp

theorem swapMatrix_mul_kronecker [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    swapMatrix * (A ⊗ₖ B) = (B ⊗ₖ A) * swapMatrix := by
  ext x y
  rw [swapMatrix_mul_apply, mul_swapMatrix_apply]
  simp [mul_comm]

theorem swapMatrix_mul_swapMatrix [Fintype ι] [DecidableEq ι] : (swapMatrix : Matrix (ι × ι) (ι × ι) ℂ) * swapMatrix = 1 := by
  ext x y
  rw [swapMatrix_mul_apply]
  simp only [swapMatrix, Matrix.of_apply, Matrix.one_apply]
  congr 1
  exact propext ⟨fun h => by rw [← Prod.swap_swap x, h, Prod.swap_swap],
    fun h => by rw [h]⟩

theorem trace_kronecker_mul_swapMatrix [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    Matrix.trace ((A ⊗ₖ B) * swapMatrix) = Matrix.trace (A * B) := by
  simp only [Matrix.trace, Matrix.diag, mul_swapMatrix_apply]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.kronecker_apply, Prod.swap_prod_mk, Matrix.mul_apply]

end Kronecker

/-! ## Reversal of indices -/

section Reversal

variable {m : ℕ}

/-- The antidiagonal permutation matrix `w`, `w_{ab} = 1` iff `a = rev b`. -/
def revMatrix : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun a b => if a = b.rev then 1 else 0

theorem revMatrix_mul_apply (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (a b : Fin (m + 1)) :
    (revMatrix * A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) a b = A a.rev b := by
  have h (k : Fin (m + 1)) : (a = k.rev) ↔ (k = a.rev) :=
    ⟨fun h => by rw [h, Fin.rev_rev], fun h => by rw [h, Fin.rev_rev]⟩
  simp only [Matrix.mul_apply, revMatrix, Matrix.of_apply, ite_mul, one_mul, zero_mul, h]
  simp

theorem mul_revMatrix_apply (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (a b : Fin (m + 1)) :
    (A * revMatrix : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) a b = A a b.rev := by
  simp only [Matrix.mul_apply, revMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  simp

theorem revMatrix_mul_revMatrix : (revMatrix : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) * revMatrix = 1 := by
  ext a b
  rw [revMatrix_mul_apply]
  simp only [revMatrix, Matrix.of_apply, Matrix.one_apply, Fin.rev_inj]

/-- `Y ↦ w Yᵀ w`: `(w Yᵀ w)_{ab} = Y_{rev b, rev a}`. -/
def revTranspose (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun a b => Y b.rev a.rev

theorem revTranspose_add (Y Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    revTranspose (Y + Z) = revTranspose Y + revTranspose Z := rfl

theorem revTranspose_sub (Y Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    revTranspose (Y - Z) = revTranspose Y - revTranspose Z := rfl

theorem revTranspose_smul (c : ℂ) (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    revTranspose (c • Y) = c • revTranspose Y := rfl

theorem revTranspose_neg (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    revTranspose (-Y) = -revTranspose Y := rfl

theorem revTranspose_zero : revTranspose (0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) = 0 := rfl

theorem revTranspose_revTranspose (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    revTranspose (revTranspose Y) = Y := by
  ext a b
  simp [revTranspose]

theorem revTranspose_mul (Y Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    revTranspose (Y * Z) = revTranspose Z * revTranspose Y := by
  ext a b
  simp only [revTranspose, Matrix.of_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

/-- The differential `Y ↦ -w Yᵀ w` of `g ↦ w (gᵀ)⁻¹ w`. -/
theorem neg_revTranspose_commutator (Y Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    -revTranspose (Y * Z - Z * Y) =
      (-revTranspose Y) * (-revTranspose Z) - (-revTranspose Z) * (-revTranspose Y) := by
  rw [revTranspose_sub, revTranspose_mul, revTranspose_mul, neg_mul_neg, neg_mul_neg, neg_sub]

theorem blockTriangular_neg_revTranspose {Y : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hY : Y.BlockTriangular id) : (-revTranspose Y).BlockTriangular id := by
  intro a b hab
  simp only [Matrix.neg_apply, revTranspose, Matrix.of_apply, neg_eq_zero]
  exact hY (Fin.rev_lt_rev.mpr hab)

end Reversal

/-! ## The tensor model of `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` -/

section TensorLie

variable {m : ℕ} (κ : Fin (m + 1) → ℤ)

/-- The matrix of the tensor model `ρ_κ(Y_f) ⊗ 1 + 1 ⊗ ρ_κ(-w Y_tᵀ w)`. -/
def tensorLieMatrix (Y : HarrisUnitaryLieAlgebra (m + 1) Bool) :
    Matrix (Fin (modelDim κ) × Fin (modelDim κ)) (Fin (modelDim κ) × Fin (modelDim κ)) ℂ :=
  modelLieMatrix κ (Y.matrices false) ⊗ₖ 1 +
    1 ⊗ₖ modelLieMatrix κ (-revTranspose (Y.matrices true))

theorem tensorLieMatrix_add (X Y : HarrisUnitaryLieAlgebra (m + 1) Bool) :
    tensorLieMatrix κ (X + Y) = tensorLieMatrix κ X + tensorLieMatrix κ Y := by
  simp only [tensorLieMatrix, HarrisUnitaryLieAlgebra.matrices_add, Pi.add_apply,
    revTranspose_add, neg_add, modelLieMatrix_add, Matrix.add_kronecker, Matrix.kronecker_add]
  abel

theorem tensorLieMatrix_smul (a : ℂ) (Y : HarrisUnitaryLieAlgebra (m + 1) Bool) :
    tensorLieMatrix κ (a • Y) = a • tensorLieMatrix κ Y := by
  simp only [tensorLieMatrix, HarrisUnitaryLieAlgebra.matrices_smul, Pi.smul_apply,
    revTranspose_smul, ← smul_neg, modelLieMatrix_smul, Matrix.smul_kronecker,
    Matrix.kronecker_smul, smul_add]

theorem tensorLieMatrix_commutator (X Y : HarrisUnitaryLieAlgebra (m + 1) Bool) :
    tensorLieMatrix κ ⁅X, Y⁆ =
      tensorLieMatrix κ X * tensorLieMatrix κ Y - tensorLieMatrix κ Y * tensorLieMatrix κ X := by
  rw [tensorLieMatrix, tensorLieMatrix, tensorLieMatrix, kronecker_sum_commutator,
    ← modelLieMatrix_commutator, ← modelLieMatrix_commutator, ← neg_revTranspose_commutator]
  simp only [HarrisUnitaryLieAlgebra.matrices_lie, Pi.sub_apply, Pi.mul_apply]

/-- The tensor model of `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)`. -/
def tensorLie :
    HarrisUnitaryLieAlgebra (m + 1) Bool →ₗ⁅ℂ⁆
      Module.End ℂ (Fin (modelDim κ) × Fin (modelDim κ) → ℂ) where
  toFun Y := Matrix.toLin' (tensorLieMatrix κ Y)
  map_add' X Y := by rw [tensorLieMatrix_add, map_add]
  map_smul' a X := by
    rw [tensorLieMatrix_smul, (Matrix.toLin' (R := ℂ)).map_smul, RingHom.id_apply]
  map_lie' {X Y} := by
    rw [tensorLieMatrix_commutator, Ring.lie_def, map_sub, Matrix.toLin'_mul, Matrix.toLin'_mul]
    rfl

theorem tensorLie_apply (Y : HarrisUnitaryLieAlgebra (m + 1) Bool)
    (v : Fin (modelDim κ) × Fin (modelDim κ) → ℂ) :
    tensorLie κ Y v = tensorLieMatrix κ Y *ᵥ v := rfl

/-- Burnside for the tensor model. -/
theorem adjoin_range_tensorLieMatrix :
    Algebra.adjoin ℂ (Set.range (tensorLieMatrix κ)) = ⊤ := by
  set S := Algebra.adjoin ℂ (Set.range (tensorLieMatrix κ))
  have hM : ∀ A, A ∈ Algebra.adjoin ℂ (Set.range (modelLieMatrix κ)) := by
    rw [adjoin_range_modelLieMatrix κ]
    exact fun A => Algebra.mem_top
  have key (φ : Matrix (Fin (modelDim κ)) (Fin (modelDim κ)) ℂ →ₐ[ℂ]
      Matrix (Fin (modelDim κ) × Fin (modelDim κ)) (Fin (modelDim κ) × Fin (modelDim κ)) ℂ)
      (hφ : ∀ Z, φ (modelLieMatrix κ Z) ∈ Set.range (tensorLieMatrix κ)) (A) : φ A ∈ S := by
    have h1 : φ A ∈ (Algebra.adjoin ℂ (Set.range (modelLieMatrix κ))).map φ :=
      Subalgebra.mem_map.mpr ⟨A, hM A, rfl⟩
    rw [AlgHom.map_adjoin] at h1
    refine Algebra.adjoin_le ?_ h1
    rintro _ ⟨_, ⟨Z, rfl⟩, rfl⟩
    exact Algebra.subset_adjoin (hφ Z)
  refine eq_top_of_kronecker_mem S (key kronLeft fun Z => ?_) (key kronRight fun Z => ?_)
  · refine ⟨HarrisUnitaryLieAlgebra.mk fun b => if b then 0 else Z, ?_⟩
    simp [tensorLieMatrix, revTranspose_zero, modelLieMatrix_zero, kronLeft]
  · refine ⟨HarrisUnitaryLieAlgebra.mk fun b => if b then -revTranspose Z else 0, ?_⟩
    simp [tensorLieMatrix, revTranspose_neg, revTranspose_revTranspose, modelLieMatrix_zero,
      kronRight]

theorem tensorLie_irreducible : IsIrreducibleLieRepresentation (tensorLie κ) := by
  have : Nonempty (Fin (modelDim κ)) := ⟨⟨0, hwDim_pos (modelExp κ)⟩⟩
  refine ⟨inferInstance, fun U hU => ?_⟩
  exact (Langlands.Plancherel.FiniteMatrixOpenness.matrix_irreducible_iff_adjoin_eq_top _).mpr
    (adjoin_range_tensorLieMatrix κ) U fun Y w hw => hU Y w hw

/-- The highest weight vector of the tensor model. -/
def tensorVector : Fin (modelDim κ) × Fin (modelDim κ) → ℂ :=
  kronVec (modelVector κ) (modelVector κ)

theorem tensorLie_tensorVector (hκ : Antitone κ) (Y : HarrisUnitaryLieAlgebra (m + 1) Bool)
    (hY : ∀ i, (Y.matrices i).BlockTriangular id) :
    tensorLie κ Y (tensorVector κ) =
      ((∑ k, (κ k : ℂ) * Y.matrices false k k) +
        ∑ k, (κ k : ℂ) * (-Y.matrices true k.rev k.rev)) • tensorVector κ := by
  rw [tensorLie_apply, tensorLieMatrix, Matrix.add_mulVec, tensorVector,
    kronecker_mulVec_kronVec, kronecker_mulVec_kronVec, Matrix.one_mulVec,
    modelLieMatrix_mulVec_modelVector κ hκ _ (hY false),
    modelLieMatrix_mulVec_modelVector κ hκ _ (blockTriangular_neg_revTranspose (hY true)),
    kronVec_smul_left, kronVec_smul_right, add_smul]
  simp [revTranspose]

/-- The tensor model has highest weight `(κ, -w₀κ)`. -/
theorem tensorLie_highestWeight (hκ : Antitone κ) :
    IsHarrisUnitaryHighestWeight (tensorLie κ) (fun b => baseChangeWeight κ (!b)) := by
  refine ⟨tensorVector κ, kronVec_ne_zero (modelVector_ne_zero κ) (modelVector_ne_zero κ),
    fun Y hY => ?_, fun Y hY => ?_⟩
  · rw [tensorLie_tensorVector κ hκ Y fun i a b h => hY i a b h.le]
    simp [fun i k => hY i k k le_rfl]
  · rw [tensorLie_tensorVector κ hκ Y fun i a b h => hY i a b h.ne']
    congr 1
    rw [Fintype.sum_bool]
    have ht : ∑ k, ((baseChangeWeight κ (!true) k : ℤ) : ℂ) * Y.matrices true k k =
        ∑ k, (κ k : ℂ) * (-Y.matrices true k.rev k.rev) := by
      rw [← Equiv.sum_comp Fin.revPerm]
      simp [baseChangeWeight]
    have hf : ∑ k, ((baseChangeWeight κ (!false) k : ℤ) : ℂ) * Y.matrices false k k =
        ∑ k, (κ k : ℂ) * Y.matrices false k k := by
      simp [baseChangeWeight]
    rw [ht, hf, add_comm]

end TensorLie

end Langlands.RealReductive.UnitaryEulerPoincare
