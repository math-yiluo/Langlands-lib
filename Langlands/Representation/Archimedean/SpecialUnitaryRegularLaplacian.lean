import Langlands.Representation.Archimedean.CochainWedgeContraction
import Langlands.Representation.Archimedean.SpecialUnitaryRegularCochainStatement
import Langlands.Representation.Archimedean.SpecialUnitaryRegularHarmonicStatement
import Langlands.Representation.Archimedean.SpecialLinearUnitaryTrickStatement
import Langlands.Representation.Tensor.UnitaryProof
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Relative cochains for `SU(p, n - p)` with unitary coefficients: the Laplacian argument

Let `π` be a representation of `𝔤 = 𝔰𝔩_n(ℂ)` on `V` with a positive definite Hermitian form
`b` for which the real form `𝔰𝔲(p, n - p)` acts by skew-Hermitian operators, and `σ` a
representation on `F` with a positive definite Hermitian form `h` for which `𝔰𝔲(n)` acts by
skew-Hermitian operators. Write `𝔤 = 𝔨 ⊕ 𝔭⁺ ⊕ 𝔭⁻` for the block decomposition
(`𝔨 = specialUnitaryCompactLie n p`, `x⁺`, `x⁻` the upper right and lower left blocks), and
`A = π ⊗ 1`, `B = 1 ⊗ σ` on `V ⊗ F`. This file uses the four maps
`x ↦ A(x⁺), A(x⁻), B(x⁺), B(x⁻)`, whose sum is `(A + B)(x⁺ + x⁻)`: on `𝔭 = 𝔭⁺ ⊕ 𝔭⁻` they
split the action `A + B`, while the compact block `x_𝔨 = x - x⁺ - x⁻` is not among them and
enters the computation through the `𝔨`-equivariance of relative cochains. It defines their
wedge operators `ε_r` and contractions `ι_r` against the Casimir tensor of `𝔰𝔩_n` for the
trace form (`laplacianWedgeFamily`, `laplacianContractionFamily`), and proves:

* the Laplacian identity `∑_r (ι_r ε_r f + ε_r ι_r f) = (Ω_B - Ω_A) f` for relative cochains
  `f` (`sum_laplacian_apply`, `sum_laplacian_apply_zero`), from the block decomposition of
  the Casimir tensor;
* every `S_{r,β}` is the adjoint of `T_r(E_β)` for the tensor product of `b` and `h`
  (`tensorInnerForm_laplacianFamily`), so that `⟨ε_r φ, ψ⟩ = (q + 1) ⟨φ, ι_r ψ⟩` for `φ` of
  degree `q`;
* hence, when `Ω_{1 ⊗ σ} = Ω_{π ⊗ 1}` on `V ⊗ F` (for instance when `Ω_π` and `Ω_σ` are the
  same scalar), every relative cochain is killed by every `ε_r` and `ι_r`; for `p ≤ n` and `σ`
  finite-dimensional and irreducible of regular highest weight,
  `SpecialUnitaryRegularHarmonicStatement` then makes it vanish outside degree `p (n - p)`
  (`relativeCochains_lieTensorRepresentation_eq_bot`).

With `SpecialLinearUnitaryTrickStatement` supplying `h`, this proves that
`SpecialLinearUnitaryTrickStatement` and `SpecialUnitaryRegularHarmonicStatement` imply
`SpecialUnitaryRegularCochainVanishingStatement`
(`specialUnitaryRegularCochainVanishing_of_unitaryTrick_of_harmonic`) and
`SpecialUnitaryRegularVanishingStatement`
(`specialUnitaryRegularVanishing_of_unitaryTrick_of_harmonic`). See
`SpecialUnitaryRegularLaplacian.md`.
-/

noncomputable section

open scoped TensorProduct Matrix

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra.SpecialLinear (sl)

/-! ## Tensor identities in `𝔤𝔩_n ⊗ 𝔤𝔩_n` -/

section MatrixTensor

variable {𝕜 : Type*} [CommRing 𝕜] {m : Type*} [Fintype m] [DecidableEq m]

/-- `∑_{i,j} u E_{ij} v ⊗ W(E_{ji}) = ∑_{i,j} E_{ij} ⊗ W(v E_{ji} u)` for a linear map `W`. -/
theorem sum_mul_single_mul_tmul_map {N : Type*} [AddCommGroup N] [Module 𝕜 N]
    (W : Matrix m m 𝕜 →ₗ[𝕜] N) (u v : Matrix m m 𝕜) :
    ∑ ij : m × m, (u * Matrix.single ij.1 ij.2 (1 : 𝕜) * v) ⊗ₜ[𝕜]
        W (Matrix.single ij.2 ij.1 (1 : 𝕜)) =
      ∑ ij : m × m, Matrix.single ij.1 ij.2 (1 : 𝕜) ⊗ₜ[𝕜]
        W (v * Matrix.single ij.2 ij.1 (1 : 𝕜) * u) := by
  have := congrArg (W.lTensor (Matrix m m 𝕜)) (sum_mul_single_mul_tmul u v)
  simpa only [map_sum, LinearMap.lTensor_tmul] using this

/-- `∑_{i,j} u E_{ij} v ⊗ a E_{ji} b = ∑_{i,j} E_{ij} ⊗ a v E_{ji} u b`. -/
theorem sum_mul_single_mul_tmul_sandwich (u v a b : Matrix m m 𝕜) :
    ∑ ij : m × m, (u * Matrix.single ij.1 ij.2 (1 : 𝕜) * v) ⊗ₜ[𝕜]
        (a * Matrix.single ij.2 ij.1 (1 : 𝕜) * b) =
      ∑ ij : m × m, Matrix.single ij.1 ij.2 (1 : 𝕜) ⊗ₜ[𝕜]
        (a * (v * Matrix.single ij.2 ij.1 (1 : 𝕜) * u) * b) :=
  sum_mul_single_mul_tmul_map (LinearMap.mulLeftRight 𝕜 (a, b)) u v

/-- `∑_{i,j} u E_{ji} v ⊗ a E_{ij} b = ∑_{i,j} E_{ij} ⊗ a v E_{ji} u b`. -/
theorem sum_mul_single_swap_mul_tmul_sandwich (u v a b : Matrix m m 𝕜) :
    ∑ ij : m × m, (u * Matrix.single ij.2 ij.1 (1 : 𝕜) * v) ⊗ₜ[𝕜]
        (a * Matrix.single ij.1 ij.2 (1 : 𝕜) * b) =
      ∑ ij : m × m, Matrix.single ij.1 ij.2 (1 : 𝕜) ⊗ₜ[𝕜]
        (a * (v * Matrix.single ij.2 ij.1 (1 : 𝕜) * u) * b) := by
  rw [← sum_mul_single_mul_tmul_sandwich]
  exact Fintype.sum_equiv (Equiv.prodComm m m) _ _ fun _ => rfl

/-- `∑_{i,j} u E_{ji} v ⊗ E_{ij} = ∑_{i,j} E_{ij} ⊗ v E_{ji} u`. -/
theorem sum_mul_single_swap_mul_tmul (u v : Matrix m m 𝕜) :
    ∑ ij : m × m, (u * Matrix.single ij.2 ij.1 (1 : 𝕜) * v) ⊗ₜ[𝕜]
        Matrix.single ij.1 ij.2 (1 : 𝕜) =
      ∑ ij : m × m, Matrix.single ij.1 ij.2 (1 : 𝕜) ⊗ₜ[𝕜]
        (v * Matrix.single ij.2 ij.1 (1 : 𝕜) * u) := by
  simpa only [one_mul, mul_one] using sum_mul_single_swap_mul_tmul_sandwich u v 1 1

variable {e e' : Matrix m m 𝕜}

/-- **The `𝔨 ⊗ 𝔭` component of the invariance of the Casimir tensor**, for complementary
idempotents `e`, `e'`: with `x_𝔭 = e x e' + e' x e`,
`∑_{i,j} ([e x e', e' E_{ji} e] + [e' x e, e E_{ji} e']) ⊗ E_{ij}
  = ∑_{i,j} (e E_{ij} e + e' E_{ij} e') ⊗ [e E_{ji} e + e' E_{ji} e', x_𝔭]`. -/
theorem sum_offBlock_lie_tmul (he : e * e = e) (he' : e' * e' = e') (hee' : e * e' = 0)
    (he'e : e' * e = 0) (x : Matrix m m 𝕜) :
    ∑ ij : m × m, (⁅e * x * e', e' * Matrix.single ij.2 ij.1 (1 : 𝕜) * e⁆ +
        ⁅e' * x * e, e * Matrix.single ij.2 ij.1 (1 : 𝕜) * e'⁆) ⊗ₜ[𝕜]
          Matrix.single ij.1 ij.2 (1 : 𝕜) =
      ∑ ij : m × m, (e * Matrix.single ij.1 ij.2 (1 : 𝕜) * e +
          e' * Matrix.single ij.1 ij.2 (1 : 𝕜) * e') ⊗ₜ[𝕜]
        ⁅e * Matrix.single ij.2 ij.1 (1 : 𝕜) * e + e' * Matrix.single ij.2 ij.1 (1 : 𝕜) * e',
          e * x * e' + e' * x * e⁆ := by
  have he2 : ∀ Z : Matrix m m 𝕜, e * (e * Z) = e * Z := fun Z => by rw [← mul_assoc, he]
  have he'2 : ∀ Z : Matrix m m 𝕜, e' * (e' * Z) = e' * Z := fun Z => by rw [← mul_assoc, he']
  have hee'2 : ∀ Z : Matrix m m 𝕜, e * (e' * Z) = 0 := fun Z => by
    rw [← mul_assoc, hee', zero_mul]
  have he'e2 : ∀ Z : Matrix m m 𝕜, e' * (e * Z) = 0 := fun Z => by
    rw [← mul_assoc, he'e, zero_mul]
  have hL : ∀ Y : Matrix m m 𝕜, ⁅e * x * e', e' * Y * e⁆ + ⁅e' * x * e, e * Y * e'⁆ =
      (e * x * e') * Y * e - e' * Y * (e * x * e') +
        ((e' * x * e) * Y * e' - e * Y * (e' * x * e)) := by
    intro Y
    simp only [Ring.lie_def, mul_assoc, he2, he'2]
  let W : Matrix m m 𝕜 →ₗ[𝕜] Matrix m m 𝕜 :=
    { toFun := fun Y => ⁅e * Y * e + e' * Y * e', e * x * e' + e' * x * e⁆
      map_add' := fun Y Z => by simp only [mul_add, add_mul, add_lie]; abel
      map_smul' := fun c Y => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, smul_lie, RingHom.id_apply] }
  have hR : ∑ ij : m × m, (e * Matrix.single ij.1 ij.2 (1 : 𝕜) * e +
          e' * Matrix.single ij.1 ij.2 (1 : 𝕜) * e') ⊗ₜ[𝕜]
        ⁅e * Matrix.single ij.2 ij.1 (1 : 𝕜) * e + e' * Matrix.single ij.2 ij.1 (1 : 𝕜) * e',
          e * x * e' + e' * x * e⁆ =
      ∑ ij : m × m, (e * Matrix.single ij.1 ij.2 (1 : 𝕜) * e) ⊗ₜ[𝕜]
          W (Matrix.single ij.2 ij.1 (1 : 𝕜)) +
        ∑ ij : m × m, (e' * Matrix.single ij.1 ij.2 (1 : 𝕜) * e') ⊗ₜ[𝕜]
          W (Matrix.single ij.2 ij.1 (1 : 𝕜)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [← TensorProduct.add_tmul]
    rfl
  rw [hR, sum_mul_single_mul_tmul_map, sum_mul_single_mul_tmul_map]
  simp only [hL, TensorProduct.add_tmul, TensorProduct.sub_tmul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, sum_mul_single_swap_mul_tmul]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← TensorProduct.tmul_add,
    ← TensorProduct.tmul_sub]
  refine Finset.sum_congr rfl fun ij _ => congrArg _ ?_
  simp only [W, LinearMap.coe_mk, AddHom.coe_mk, Ring.lie_def, mul_add, add_mul, mul_assoc, he2,
    he'2, hee'2, he'e2, he, he', hee', he'e, mul_zero, add_zero, zero_add]
  abel

/-- **The decomposition `𝔤 = 𝔭⁺ ⊕ 𝔭⁻ ⊕ 𝔨` of the Casimir tensor**, for complementary
idempotents `e + e' = 1`:
`∑_{i,j} (e' E_{ji} e ⊗ e E_{ij} e' + e E_{ji} e' ⊗ e' E_{ij} e
  + (e E_{ij} e + e' E_{ij} e') ⊗ (e E_{ji} e + e' E_{ji} e')) = ∑_{i,j} E_{ij} ⊗ E_{ji}`. -/
theorem sum_block_decomposition_tmul (he : e * e = e) (he' : e' * e' = e') (hee' : e * e' = 0)
    (he'e : e' * e = 0) (h1 : e + e' = 1) :
    ∑ ij : m × m, ((e' * Matrix.single ij.2 ij.1 (1 : 𝕜) * e) ⊗ₜ[𝕜]
        (e * Matrix.single ij.1 ij.2 (1 : 𝕜) * e') +
      (e * Matrix.single ij.2 ij.1 (1 : 𝕜) * e') ⊗ₜ[𝕜]
        (e' * Matrix.single ij.1 ij.2 (1 : 𝕜) * e) +
      (e * Matrix.single ij.1 ij.2 (1 : 𝕜) * e + e' * Matrix.single ij.1 ij.2 (1 : 𝕜) * e') ⊗ₜ[𝕜]
        (e * Matrix.single ij.2 ij.1 (1 : 𝕜) * e + e' * Matrix.single ij.2 ij.1 (1 : 𝕜) * e')) =
      ∑ ij : m × m, Matrix.single ij.1 ij.2 (1 : 𝕜) ⊗ₜ[𝕜] Matrix.single ij.2 ij.1 (1 : 𝕜) := by
  have he2 : ∀ Z : Matrix m m 𝕜, e * (e * Z) = e * Z := fun Z => by rw [← mul_assoc, he]
  have he'2 : ∀ Z : Matrix m m 𝕜, e' * (e' * Z) = e' * Z := fun Z => by rw [← mul_assoc, he']
  have hee'2 : ∀ Z : Matrix m m 𝕜, e * (e' * Z) = 0 := fun Z => by
    rw [← mul_assoc, hee', zero_mul]
  have he'e2 : ∀ Z : Matrix m m 𝕜, e' * (e * Z) = 0 := fun Z => by
    rw [← mul_assoc, he'e, zero_mul]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, Finset.sum_add_distrib,
    sum_mul_single_swap_mul_tmul_sandwich, sum_mul_single_mul_tmul_sandwich]
  simp only [← Finset.sum_add_distrib, ← TensorProduct.tmul_add]
  refine Finset.sum_congr rfl fun ij _ => congrArg _ ?_
  have hY : Matrix.single ij.2 ij.1 (1 : 𝕜) =
      (e + e') * Matrix.single ij.2 ij.1 (1 : 𝕜) * (e + e') := by
    rw [h1, one_mul, mul_one]
  conv_rhs => rw [hY]
  simp only [mul_add, add_mul, mul_assoc, he2, he'2, hee'2, he'e2, he, he', zero_mul, add_zero,
    zero_add]
  abel

end MatrixTensor

/-! ## The block decomposition `𝔤 = 𝔨 ⊕ 𝔭⁺ ⊕ 𝔭⁻` -/

section Blocks

variable (n p : ℕ)

/-- The diagonal idempotent `diag(1_p, 0_{n-p})`. -/
def firstBlockIdempotent : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i => if (i : ℕ) < p then 1 else 0

/-- The diagonal idempotent `diag(0_p, 1_{n-p})`. -/
def secondBlockIdempotent : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i => if (i : ℕ) < p then 0 else 1

theorem firstBlockIdempotent_mul_self :
    firstBlockIdempotent n p * firstBlockIdempotent n p = firstBlockIdempotent n p := by
  rw [firstBlockIdempotent, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> simp

theorem secondBlockIdempotent_mul_self :
    secondBlockIdempotent n p * secondBlockIdempotent n p = secondBlockIdempotent n p := by
  rw [secondBlockIdempotent, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split_ifs <;> simp

theorem firstBlockIdempotent_mul_second :
    firstBlockIdempotent n p * secondBlockIdempotent n p = 0 := by
  rw [firstBlockIdempotent, secondBlockIdempotent, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_zero]
  congr 1
  funext i
  split_ifs <;> simp

theorem secondBlockIdempotent_mul_first :
    secondBlockIdempotent n p * firstBlockIdempotent n p = 0 := by
  rw [firstBlockIdempotent, secondBlockIdempotent, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_zero]
  congr 1
  funext i
  split_ifs <;> simp

theorem firstBlockIdempotent_add_second :
    firstBlockIdempotent n p + secondBlockIdempotent n p = 1 := by
  rw [firstBlockIdempotent, secondBlockIdempotent, Matrix.diagonal_add, ← Matrix.diagonal_one]
  congr 1
  funext i
  split_ifs <;> simp

theorem signatureMatrix_eq_sub :
    Langlands.Shimura.signatureMatrix n p =
      firstBlockIdempotent n p - secondBlockIdempotent n p := by
  rw [Langlands.Shimura.signatureMatrix, firstBlockIdempotent, secondBlockIdempotent,
    Matrix.diagonal_sub]
  congr 1
  funext i
  split_ifs <;> simp

/-- The upper right block of `X` is `e X e'`, `e = diag(1_p, 0)`, `e' = diag(0, 1_{n-p})`. -/
theorem val_upperBlockMatrix (X : Matrix (Fin n) (Fin n) ℂ) :
    (upperBlockMatrix n p X : Matrix (Fin n) (Fin n) ℂ) =
      firstBlockIdempotent n p * X * secondBlockIdempotent n p := by
  ext a b
  simp only [upperBlockMatrix, Matrix.of_apply, firstBlockIdempotent, secondBlockIdempotent,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  split_ifs <;> first | omega | simp

/-- The lower left block of `X` is `e' X e`. -/
theorem val_lowerBlockMatrix (X : Matrix (Fin n) (Fin n) ℂ) :
    (lowerBlockMatrix n p X : Matrix (Fin n) (Fin n) ℂ) =
      secondBlockIdempotent n p * X * firstBlockIdempotent n p := by
  ext a b
  simp only [lowerBlockMatrix, Matrix.of_apply, firstBlockIdempotent, secondBlockIdempotent,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  split_ifs <;> first | omega | simp

theorem val_specialUnitaryUpperBlock (X : sl (Fin n) ℂ) :
    (specialUnitaryUpperBlock n p X : Matrix (Fin n) (Fin n) ℂ) =
      firstBlockIdempotent n p * X * secondBlockIdempotent n p :=
  val_upperBlockMatrix n p X

theorem val_specialUnitaryLowerBlock (X : sl (Fin n) ℂ) :
    (specialUnitaryLowerBlock n p X : Matrix (Fin n) (Fin n) ℂ) =
      secondBlockIdempotent n p * X * firstBlockIdempotent n p :=
  val_lowerBlockMatrix n p X

/-- The projection of `𝔰𝔩_n(ℂ)` onto the block-diagonal part `𝔨`, along `𝔭⁺ ⊕ 𝔭⁻`:
`x ↦ x - x⁺ - x⁻`. -/
def specialUnitaryCompactBlock : sl (Fin n) ℂ →ₗ[ℂ] sl (Fin n) ℂ :=
  LinearMap.id - specialUnitaryUpperBlock n p - specialUnitaryLowerBlock n p

theorem specialUnitaryCompactBlock_apply (X : sl (Fin n) ℂ) :
    specialUnitaryCompactBlock n p X =
      X - specialUnitaryUpperBlock n p X - specialUnitaryLowerBlock n p X :=
  rfl

/-- Every matrix is the sum of its four blocks `e X e + e X e' + e' X e + e' X e'`. -/
theorem block_decomposition (X : Matrix (Fin n) (Fin n) ℂ) :
    X = firstBlockIdempotent n p * X * firstBlockIdempotent n p +
      firstBlockIdempotent n p * X * secondBlockIdempotent n p +
      secondBlockIdempotent n p * X * firstBlockIdempotent n p +
      secondBlockIdempotent n p * X * secondBlockIdempotent n p := by
  conv_lhs => rw [← one_mul X, ← mul_one (1 * X), ← firstBlockIdempotent_add_second n p]
  simp only [mul_add, add_mul]
  abel

theorem val_specialUnitaryCompactBlock (X : sl (Fin n) ℂ) :
    (specialUnitaryCompactBlock n p X : Matrix (Fin n) (Fin n) ℂ) =
      firstBlockIdempotent n p * X * firstBlockIdempotent n p +
        secondBlockIdempotent n p * X * secondBlockIdempotent n p := by
  rw [specialUnitaryCompactBlock_apply, AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub,
    val_specialUnitaryUpperBlock, val_specialUnitaryLowerBlock, sub_sub, sub_eq_iff_eq_add]
  conv_lhs => rw [block_decomposition n p (X : Matrix (Fin n) (Fin n) ℂ)]
  abel

/-- The block-diagonal part of `x` lies in `𝔨`. -/
theorem specialUnitaryCompactBlock_mem (X : sl (Fin n) ℂ) :
    specialUnitaryCompactBlock n p X ∈ specialUnitaryCompactLie n p := by
  change (specialUnitaryCompactBlock n p X : Matrix (Fin n) (Fin n) ℂ) *
    Langlands.Shimura.signatureMatrix n p =
      Langlands.Shimura.signatureMatrix n p * (specialUnitaryCompactBlock n p X)
  have he := firstBlockIdempotent_mul_self n p
  have he' := secondBlockIdempotent_mul_self n p
  have hee' := firstBlockIdempotent_mul_second n p
  have he'e := secondBlockIdempotent_mul_first n p
  have he2 : ∀ Z, firstBlockIdempotent n p * (firstBlockIdempotent n p * Z) =
      firstBlockIdempotent n p * Z := fun Z => by rw [← mul_assoc, he]
  have he'2 : ∀ Z, secondBlockIdempotent n p * (secondBlockIdempotent n p * Z) =
      secondBlockIdempotent n p * Z := fun Z => by rw [← mul_assoc, he']
  have hee'2 : ∀ Z : Matrix (Fin n) (Fin n) ℂ,
      firstBlockIdempotent n p * (secondBlockIdempotent n p * Z) = 0 := fun Z => by
    rw [← mul_assoc, hee', zero_mul]
  have he'e2 : ∀ Z : Matrix (Fin n) (Fin n) ℂ,
      secondBlockIdempotent n p * (firstBlockIdempotent n p * Z) = 0 := fun Z => by
    rw [← mul_assoc, he'e, zero_mul]
  rw [val_specialUnitaryCompactBlock, signatureMatrix_eq_sub]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, he, he', hee', he'e, he2, he'2,
    hee'2, he'e2, mul_zero]
  abel

/-! ### The projection `slProjection` and the blocks -/

theorem slProjection_upper (X : Matrix (Fin n) (Fin n) ℂ) :
    slProjection ℂ (Fin n) (firstBlockIdempotent n p * X * secondBlockIdempotent n p) =
      specialUnitaryUpperBlock n p (slProjection ℂ (Fin n) X) := by
  ext : 1
  rw [val_specialUnitaryUpperBlock, val_slProjection, val_slProjection]
  have ht : Matrix.trace (firstBlockIdempotent n p * X * secondBlockIdempotent n p) = 0 := by
    rw [Matrix.trace_mul_cycle, secondBlockIdempotent_mul_first, zero_mul, Matrix.trace_zero]
  rw [ht, zero_div, zero_smul, sub_zero, mul_sub, sub_mul, mul_smul_comm, mul_one,
    smul_mul_assoc, firstBlockIdempotent_mul_second, smul_zero, sub_zero]

theorem slProjection_lower (X : Matrix (Fin n) (Fin n) ℂ) :
    slProjection ℂ (Fin n) (secondBlockIdempotent n p * X * firstBlockIdempotent n p) =
      specialUnitaryLowerBlock n p (slProjection ℂ (Fin n) X) := by
  ext : 1
  rw [val_specialUnitaryLowerBlock, val_slProjection, val_slProjection]
  have ht : Matrix.trace (secondBlockIdempotent n p * X * firstBlockIdempotent n p) = 0 := by
    rw [Matrix.trace_mul_cycle, firstBlockIdempotent_mul_second, zero_mul, Matrix.trace_zero]
  rw [ht, zero_div, zero_smul, sub_zero, mul_sub, sub_mul, mul_smul_comm, mul_one,
    smul_mul_assoc, secondBlockIdempotent_mul_first, smul_zero, sub_zero]

theorem slProjection_diagonalBlocks (X : Matrix (Fin n) (Fin n) ℂ) :
    slProjection ℂ (Fin n) (firstBlockIdempotent n p * X * firstBlockIdempotent n p +
        secondBlockIdempotent n p * X * secondBlockIdempotent n p) =
      specialUnitaryCompactBlock n p (slProjection ℂ (Fin n) X) := by
  ext : 1
  rw [val_specialUnitaryCompactBlock, val_slProjection, val_slProjection]
  have ht : Matrix.trace (firstBlockIdempotent n p * X * firstBlockIdempotent n p +
      secondBlockIdempotent n p * X * secondBlockIdempotent n p) = Matrix.trace X := by
    rw [Matrix.trace_add, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle (secondBlockIdempotent n p),
      firstBlockIdempotent_mul_self, secondBlockIdempotent_mul_self, ← Matrix.trace_add,
      ← add_mul, firstBlockIdempotent_add_second, one_mul]
  rw [ht]
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
    firstBlockIdempotent_mul_self, secondBlockIdempotent_mul_self]
  rw [← firstBlockIdempotent_add_second n p, smul_add]
  abel

theorem slProjection_lie (U W : Matrix (Fin n) (Fin n) ℂ) :
    slProjection ℂ (Fin n) ⁅U, W⁆ = ⁅slProjection ℂ (Fin n) U, slProjection ℂ (Fin n) W⁆ := by
  rw [lie_slProjection]
  congr 1
  rw [val_slProjection, sub_lie, smul_lie, Ring.lie_def (1 : Matrix (Fin n) (Fin n) ℂ), one_mul,
    mul_one, sub_self, smul_zero, sub_zero]

end Blocks

/-! ## The Casimir tensor and the blocks -/

section CasimirBlocks

variable (n p : ℕ)

/-- `Z(x, β) = [x⁺, (E'_β)⁻] + [x⁻, (E'_β)⁺]`, where `E'_β = slCasimirRight ℂ (Fin n) β`. -/
def offBlockBracket (x : sl (Fin n) ℂ) (β : Fin n × Fin n) : sl (Fin n) ℂ :=
  ⁅specialUnitaryUpperBlock n p x, specialUnitaryLowerBlock n p (slCasimirRight ℂ (Fin n) β)⁆ +
    ⁅specialUnitaryLowerBlock n p x, specialUnitaryUpperBlock n p (slCasimirRight ℂ (Fin n) β)⁆

/-- **The `𝔨 ⊗ 𝔭` component of the invariance of the Casimir tensor of `𝔰𝔩_n`**:
`∑_β Z(x, β) ⊗ E_β = ∑_β (E_β)_𝔨 ⊗ [(E'_β)_𝔨, x⁺ + x⁻]`. -/
theorem sum_offBlockBracket_tmul (x : sl (Fin n) ℂ) :
    ∑ β, offBlockBracket n p x β ⊗ₜ[ℂ] slCasimirLeft ℂ (Fin n) β =
      ∑ β, specialUnitaryCompactBlock n p (slCasimirLeft ℂ (Fin n) β) ⊗ₜ[ℂ]
        ⁅specialUnitaryCompactBlock n p (slCasimirRight ℂ (Fin n) β),
          specialUnitaryUpperBlock n p x + specialUnitaryLowerBlock n p x⁆ := by
  have h := congrArg (TensorProduct.map (slProjection ℂ (Fin n)) (slProjection ℂ (Fin n)))
    (sum_offBlock_lie_tmul (firstBlockIdempotent_mul_self n p)
      (secondBlockIdempotent_mul_self n p) (firstBlockIdempotent_mul_second n p)
      (secondBlockIdempotent_mul_first n p) (x : Matrix (Fin n) (Fin n) ℂ))
  simp only [map_sum, TensorProduct.map_tmul] at h
  simp only [slProjection_lie, slProjection_diagonalBlocks] at h
  simp only [map_add (slProjection ℂ (Fin n)), slProjection_lie, slProjection_upper,
    slProjection_lower, slProjection_val] at h
  exact h

/-- **The decomposition `𝔤 = 𝔭⁺ ⊕ 𝔭⁻ ⊕ 𝔨` of the Casimir tensor of `𝔰𝔩_n`**:
`∑_β ((E'_β)⁻ ⊗ (E_β)⁺ + (E'_β)⁺ ⊗ (E_β)⁻ + (E_β)_𝔨 ⊗ (E'_β)_𝔨) = ∑_β E_β ⊗ E'_β`. -/
theorem sum_block_slCasimir_tmul :
    ∑ β, (specialUnitaryLowerBlock n p (slCasimirRight ℂ (Fin n) β) ⊗ₜ[ℂ]
          specialUnitaryUpperBlock n p (slCasimirLeft ℂ (Fin n) β) +
        specialUnitaryUpperBlock n p (slCasimirRight ℂ (Fin n) β) ⊗ₜ[ℂ]
          specialUnitaryLowerBlock n p (slCasimirLeft ℂ (Fin n) β) +
        specialUnitaryCompactBlock n p (slCasimirLeft ℂ (Fin n) β) ⊗ₜ[ℂ]
          specialUnitaryCompactBlock n p (slCasimirRight ℂ (Fin n) β)) =
      ∑ β, slCasimirLeft ℂ (Fin n) β ⊗ₜ[ℂ] slCasimirRight ℂ (Fin n) β := by
  have h := congrArg (TensorProduct.map (slProjection ℂ (Fin n)) (slProjection ℂ (Fin n)))
    (sum_block_decomposition_tmul (firstBlockIdempotent_mul_self n p)
      (secondBlockIdempotent_mul_self n p) (firstBlockIdempotent_mul_second n p)
      (secondBlockIdempotent_mul_first n p) (firstBlockIdempotent_add_second n p))
  simp only [map_sum, map_add (TensorProduct.map (slProjection ℂ (Fin n)) (slProjection ℂ (Fin n))),
    TensorProduct.map_tmul, slProjection_diagonalBlocks, slProjection_upper,
    slProjection_lower] at h
  exact h

/-- The upper right block of `E_{ab}`. -/
theorem specialUnitaryUpperBlock_slCasimirLeft (a b : Fin n) :
    specialUnitaryUpperBlock n p (slCasimirLeft ℂ (Fin n) (a, b)) =
      if (a : ℕ) < p ∧ p ≤ (b : ℕ) then slCasimirLeft ℂ (Fin n) (a, b) else 0 := by
  ext r s
  change (if (r : ℕ) < p ∧ p ≤ (s : ℕ) then _ else 0) = _
  by_cases hab : (a : ℕ) < p ∧ p ≤ (b : ℕ)
  · have hne : a ≠ b := fun h => by subst h; omega
    simp only [hab, and_self, ↓reduceIte, slCasimirLeft, val_slProjection,
      Matrix.trace_single_eq_of_ne _ _ _ hne, zero_div, zero_smul, sub_zero]
    by_cases h1 : (r : ℕ) < p ∧ p ≤ (s : ℕ)
    · simp only [h1, and_self, ↓reduceIte]
    · simp only [h1, ↓reduceIte, Matrix.single_apply]
      split_ifs with h2
      · obtain ⟨rfl, rfl⟩ := h2
        exact absurd hab h1
      · rfl
  · simp only [hab, ↓reduceIte, ZeroMemClass.coe_zero, Matrix.zero_apply]
    by_cases h1 : (r : ℕ) < p ∧ p ≤ (s : ℕ)
    · have hrs : r ≠ s := fun h => by subst h; omega
      simp only [h1, and_self, ↓reduceIte, slCasimirLeft, val_slProjection, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply_ne hrs, smul_zero, sub_zero, Matrix.single_apply]
      split_ifs with h2
      · obtain ⟨rfl, rfl⟩ := h2
        exact absurd h1 hab
      · rfl
    · simp only [h1, ↓reduceIte]

/-- The lower left block of `E_{ab}`. -/
theorem specialUnitaryLowerBlock_slCasimirLeft (a b : Fin n) :
    specialUnitaryLowerBlock n p (slCasimirLeft ℂ (Fin n) (a, b)) =
      if (b : ℕ) < p ∧ p ≤ (a : ℕ) then slCasimirLeft ℂ (Fin n) (a, b) else 0 := by
  ext r s
  change (if (s : ℕ) < p ∧ p ≤ (r : ℕ) then _ else 0) = _
  by_cases hab : (b : ℕ) < p ∧ p ≤ (a : ℕ)
  · have hne : a ≠ b := fun h => by subst h; omega
    simp only [hab, and_self, ↓reduceIte, slCasimirLeft, val_slProjection,
      Matrix.trace_single_eq_of_ne _ _ _ hne, zero_div, zero_smul, sub_zero]
    by_cases h1 : (s : ℕ) < p ∧ p ≤ (r : ℕ)
    · simp only [h1, and_self, ↓reduceIte]
    · simp only [h1, ↓reduceIte, Matrix.single_apply]
      split_ifs with h2
      · obtain ⟨rfl, rfl⟩ := h2
        exact absurd hab h1
      · rfl
  · simp only [hab, ↓reduceIte, ZeroMemClass.coe_zero, Matrix.zero_apply]
    by_cases h1 : (s : ℕ) < p ∧ p ≤ (r : ℕ)
    · have hrs : r ≠ s := fun h => by subst h; omega
      simp only [h1, and_self, ↓reduceIte, slCasimirLeft, val_slProjection, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply_ne hrs, smul_zero, sub_zero, Matrix.single_apply]
      split_ifs with h2
      · obtain ⟨rfl, rfl⟩ := h2
        exact absurd h1 hab
      · rfl
    · simp only [h1, ↓reduceIte]

/-- `E_{ab}` is the matrix unit itself for `a ≠ b`. -/
theorem val_slCasimirLeft_of_ne {a b : Fin n} (hab : a ≠ b) :
    (slCasimirLeft ℂ (Fin n) (a, b) : Matrix (Fin n) (Fin n) ℂ) = Matrix.single a b 1 := by
  simp only [slCasimirLeft, val_slProjection, Matrix.trace_single_eq_of_ne _ _ _ hab, zero_div,
    zero_smul, sub_zero]

/-- The elements `E_β` span `𝔰𝔩_n(ℂ)`: `x = ∑_{a,b} x_{ab} E_{ab}`. -/
theorem eq_sum_smul_slCasimirLeft (x : sl (Fin n) ℂ) :
    x = ∑ β, (x : Matrix (Fin n) (Fin n) ℂ) β.1 β.2 • slCasimirLeft ℂ (Fin n) β := by
  have h : ∑ β, (x : Matrix (Fin n) (Fin n) ℂ) β.1 β.2 • slCasimirLeft ℂ (Fin n) β =
      slProjection ℂ (Fin n) (∑ β : Fin n × Fin n,
        Matrix.single β.1 β.2 ((x : Matrix (Fin n) (Fin n) ℂ) β.1 β.2)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [slCasimirLeft, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h, Fintype.sum_prod_type]
  conv_lhs => rw [← slProjection_val x]
  congr 1
  exact Matrix.matrix_eq_sum_single _

end CasimirBlocks

/-! ## The four wedge and contraction operators and the Laplacian identity -/

section Laplacian

variable (n p : ℕ) {M : Type*} [AddCommGroup M] [Module ℂ M]
  (A B : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ M)

/-- The four operators `T_r : 𝔤 → End(M)`, `x ↦ A(x⁺), A(x⁻), B(x⁺), B(x⁻)`. -/
def laplacianWedgeFamily : Fin 4 → sl (Fin n) ℂ →ₗ[ℂ] Module.End ℂ M :=
  ![(A : sl (Fin n) ℂ →ₗ[ℂ] Module.End ℂ M) ∘ₗ specialUnitaryUpperBlock n p,
    (A : sl (Fin n) ℂ →ₗ[ℂ] Module.End ℂ M) ∘ₗ specialUnitaryLowerBlock n p,
    (B : sl (Fin n) ℂ →ₗ[ℂ] Module.End ℂ M) ∘ₗ specialUnitaryUpperBlock n p,
    (B : sl (Fin n) ℂ →ₗ[ℂ] Module.End ℂ M) ∘ₗ specialUnitaryLowerBlock n p]

/-- The four families `S_r β`: `-A((E'_β)⁻), -A((E'_β)⁺), B((E'_β)⁻), B((E'_β)⁺)`. -/
def laplacianContractionFamily : Fin 4 → Fin n × Fin n → Module.End ℂ M :=
  ![fun β => -A (specialUnitaryLowerBlock n p (slCasimirRight ℂ (Fin n) β)),
    fun β => -A (specialUnitaryUpperBlock n p (slCasimirRight ℂ (Fin n) β)),
    fun β => B (specialUnitaryLowerBlock n p (slCasimirRight ℂ (Fin n) β)),
    fun β => B (specialUnitaryUpperBlock n p (slCasimirRight ℂ (Fin n) β))]

/-- `∑_r [T_r(x), S_r β] = B(Z(x, β)) - A(Z(x, β))`. -/
theorem sum_laplacianFamily_commutator (x : sl (Fin n) ℂ) (β : Fin n × Fin n) (t : M) :
    ∑ r, (laplacianWedgeFamily n p A B r x (laplacianContractionFamily n p A B r β t) -
        laplacianContractionFamily n p A B r β (laplacianWedgeFamily n p A B r x t)) =
      B (offBlockBracket n p x β) t - A (offBlockBracket n p x β) t := by
  simp only [Fin.sum_univ_four, laplacianWedgeFamily, laplacianContractionFamily,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, LinearMap.coe_comp, Function.comp_apply, LieHom.coe_toLinearMap,
    offBlockBracket, map_add, LieHom.map_lie, Ring.lie_def, LinearMap.add_apply,
    LinearMap.sub_apply, Module.End.mul_apply, LinearMap.neg_apply, map_neg]
  abel

/-- The `A`- and `B`-parts of the Casimir operator. -/
theorem sum_block_casimir_apply (C : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ M) (t : M) :
    ∑ β, (C (specialUnitaryLowerBlock n p (slCasimirRight ℂ (Fin n) β))
          (C (specialUnitaryUpperBlock n p (slCasimirLeft ℂ (Fin n) β)) t) +
        C (specialUnitaryUpperBlock n p (slCasimirRight ℂ (Fin n) β))
          (C (specialUnitaryLowerBlock n p (slCasimirLeft ℂ (Fin n) β)) t) +
        C (specialUnitaryCompactBlock n p (slCasimirLeft ℂ (Fin n) β))
          (C (specialUnitaryCompactBlock n p (slCasimirRight ℂ (Fin n) β)) t)) =
      slCasimir C t := by
  have h := congrArg (TensorProduct.lift (LinearMap.mk₂ ℂ (fun u w => C u (C w t))
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp))) (sum_block_slCasimir_tmul n p)
  simp only [map_sum, map_add, TensorProduct.lift.tmul, LinearMap.mk₂_apply] at h
  rw [h, slCasimir, casimirOperator_apply]

/-- **The operator identity behind the Laplacian**: for commuting `A` and `B`,
`∑_r ∑_β S_r β T_r(E_β) + ∑_β (B - A)((E_β)_𝔨) (A + B)((E'_β)_𝔨) = Ω_B - Ω_A`. -/
theorem sum_laplacianFamily_casimir (hAB : ∀ x y, A x * B y = B y * A x) (t : M) :
    ∑ r, ∑ β, laplacianContractionFamily n p A B r β
        (laplacianWedgeFamily n p A B r (slCasimirLeft ℂ (Fin n) β) t) +
      ∑ β, (B (specialUnitaryCompactBlock n p (slCasimirLeft ℂ (Fin n) β))
          (A (specialUnitaryCompactBlock n p (slCasimirRight ℂ (Fin n) β)) t +
            B (specialUnitaryCompactBlock n p (slCasimirRight ℂ (Fin n) β)) t) -
        A (specialUnitaryCompactBlock n p (slCasimirLeft ℂ (Fin n) β))
          (A (specialUnitaryCompactBlock n p (slCasimirRight ℂ (Fin n) β)) t +
            B (specialUnitaryCompactBlock n p (slCasimirRight ℂ (Fin n) β)) t)) =
      slCasimir B t - slCasimir A t := by
  have hX : ∑ β, B (specialUnitaryCompactBlock n p (slCasimirLeft ℂ (Fin n) β))
        (A (specialUnitaryCompactBlock n p (slCasimirRight ℂ (Fin n) β)) t) =
      ∑ β, A (specialUnitaryCompactBlock n p (slCasimirLeft ℂ (Fin n) β))
        (B (specialUnitaryCompactBlock n p (slCasimirRight ℂ (Fin n) β)) t) := by
    refine Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n)) _ _ fun β => ?_
    have := LinearMap.congr_fun (hAB (specialUnitaryCompactBlock n p (slCasimirRight ℂ (Fin n) β))
      (specialUnitaryCompactBlock n p (slCasimirLeft ℂ (Fin n) β))) t
    simp only [Module.End.mul_apply] at this
    rw [← this]
    rfl
  rw [← sum_block_casimir_apply n p A t, ← sum_block_casimir_apply n p B t]
  simp only [Fin.sum_univ_four, laplacianWedgeFamily, laplacianContractionFamily,
    Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, LinearMap.coe_comp, Function.comp_apply, LieHom.coe_toLinearMap,
    LinearMap.neg_apply, map_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, hX]
  abel

variable (ρ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ M)

/-- **The commutator terms of the Laplacian on relative cochains**: for a relative cochain `f`,
`∑_r ∑_k ∑_β [T_r(y_k), S_r β] f(y with y_k replaced by E_β)
  = ∑_β (B - A)((E_β)_𝔨) ρ((E'_β)_𝔨) f(y)`. -/
theorem sum_laplacianFamily_commutator_cochain {i : ℕ} (f : sl (Fin n) ℂ [⋀^Fin i]→ₗ[ℂ] M)
    (hf : f ∈ relativeCochains ρ (specialUnitaryCompactLie n p) i) (y : Fin i → sl (Fin n) ℂ) :
    ∑ r, ∑ k : Fin i, ∑ β, laplacianWedgeFamily n p A B r (y k)
        (laplacianContractionFamily n p A B r β
          (f (Function.update y k (slCasimirLeft ℂ (Fin n) β)))) -
      ∑ r, ∑ k : Fin i, ∑ β, laplacianContractionFamily n p A B r β
        (laplacianWedgeFamily n p A B r (y k)
          (f (Function.update y k (slCasimirLeft ℂ (Fin n) β)))) =
      ∑ β, (B (specialUnitaryCompactBlock n p (slCasimirLeft ℂ (Fin n) β))
          (ρ (specialUnitaryCompactBlock n p (slCasimirRight ℂ (Fin n) β)) (f y)) -
        A (specialUnitaryCompactBlock n p (slCasimirLeft ℂ (Fin n) β))
          (ρ (specialUnitaryCompactBlock n p (slCasimirRight ℂ (Fin n) β)) (f y))) := by
  rw [← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => Finset.sum_comm) ?_
  simp only [sum_laplacianFamily_commutator]
  have hk : ∀ k : Fin i, ∑ β, (B (offBlockBracket n p (y k) β)
        (f (Function.update y k (slCasimirLeft ℂ (Fin n) β))) -
      A (offBlockBracket n p (y k) β) (f (Function.update y k (slCasimirLeft ℂ (Fin n) β)))) =
      ∑ β, (B (specialUnitaryCompactBlock n p (slCasimirLeft ℂ (Fin n) β))
          (f (Function.update y k
            ⁅specialUnitaryCompactBlock n p (slCasimirRight ℂ (Fin n) β), y k⁆)) -
        A (specialUnitaryCompactBlock n p (slCasimirLeft ℂ (Fin n) β))
          (f (Function.update y k
            ⁅specialUnitaryCompactBlock n p (slCasimirRight ℂ (Fin n) β), y k⁆))) := by
    intro k
    have h := congrArg (TensorProduct.lift (LinearMap.mk₂ ℂ
      (fun u w => B u (f (Function.update y k w)) - A u (f (Function.update y k w)))
      (fun _ _ _ => by simp only [map_add, LinearMap.add_apply]; abel)
      (fun _ _ _ => by simp only [map_smul, LinearMap.smul_apply, smul_sub])
      (fun _ _ _ => by simp only [AlternatingMap.map_update_add, map_add]; abel)
      (fun _ _ _ => by simp only [AlternatingMap.map_update_smul, map_smul, smul_sub])))
      (sum_offBlockBracket_tmul n p (y k))
    simp only [map_sum, TensorProduct.lift.tmul, LinearMap.mk₂_apply] at h
    rw [h]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hy : f (Function.update y k
          ⁅specialUnitaryCompactBlock n p (slCasimirRight ℂ (Fin n) β),
            specialUnitaryUpperBlock n p (y k) + specialUnitaryLowerBlock n p (y k)⁆) =
        f (Function.update y k
          ⁅specialUnitaryCompactBlock n p (slCasimirRight ℂ (Fin n) β), y k⁆) := by
      have hyk : y k = (specialUnitaryUpperBlock n p (y k) + specialUnitaryLowerBlock n p (y k)) +
          specialUnitaryCompactBlock n p (y k) := by
        rw [specialUnitaryCompactBlock_apply]
        abel
      have hmem : ⁅specialUnitaryCompactBlock n p (slCasimirRight ℂ (Fin n) β),
          specialUnitaryCompactBlock n p (y k)⁆ ∈ specialUnitaryCompactLie n p :=
        LieSubalgebra.lie_mem _ (specialUnitaryCompactBlock_mem n p _)
          (specialUnitaryCompactBlock_mem n p _)
      have h0 := hf.1 (Function.update y k ⁅specialUnitaryCompactBlock n p
        (slCasimirRight ℂ (Fin n) β), specialUnitaryCompactBlock n p (y k)⁆) k
          (by rw [Function.update_self]; exact hmem)
      have h2 : ⁅specialUnitaryCompactBlock n p (slCasimirRight ℂ (Fin n) β), y k⁆ =
          ⁅specialUnitaryCompactBlock n p (slCasimirRight ℂ (Fin n) β),
            specialUnitaryUpperBlock n p (y k) + specialUnitaryLowerBlock n p (y k)⁆ +
          ⁅specialUnitaryCompactBlock n p (slCasimirRight ℂ (Fin n) β),
            specialUnitaryCompactBlock n p (y k)⁆ := by
        rw [← lie_add, ← hyk]
      rw [h2, AlternatingMap.map_update_add, h0, add_zero]
    rw [hy]
  refine (Finset.sum_congr rfl fun k _ => hk k).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  have h3 := hf.2 _ (specialUnitaryCompactBlock_mem n p (slCasimirRight ℂ (Fin n) β)) y
  rw [h3, map_sum, map_sum, Finset.sum_sub_distrib]

/-- **The Laplacian identity on relative cochains of positive degree**: for commuting `A`, `B`
and a relative cochain `f` of degree `q + 1` for `ρ = A + B`,
`∑_r (ι_r ε_r f + ε_r ι_r f)(y) = (Ω_B - Ω_A) f(y)`. -/
theorem sum_laplacian_apply (hρ : ∀ x, ρ x = A x + B x) (hAB : ∀ x y, A x * B y = B y * A x)
    {q : ℕ} (f : sl (Fin n) ℂ [⋀^Fin (q + 1)]→ₗ[ℂ] M)
    (hf : f ∈ relativeCochains ρ (specialUnitaryCompactLie n p) (q + 1))
    (y : Fin (q + 1) → sl (Fin n) ℂ) :
    ∑ r, (contractionOperator (laplacianContractionFamily n p A B r) (slCasimirLeft ℂ (Fin n))
        (wedgeOperator (laplacianWedgeFamily n p A B r) f) y +
      wedgeOperator (laplacianWedgeFamily n p A B r) (contractionOperator
        (laplacianContractionFamily n p A B r) (slCasimirLeft ℂ (Fin n)) f) y) =
      slCasimir B (f y) - slCasimir A (f y) := by
  have h2 := sum_laplacianFamily_commutator_cochain n p A B ρ f hf y
  simp only [hρ, LinearMap.add_apply] at h2
  rw [← sum_laplacianFamily_casimir n p A B hAB (f y), ← h2]
  simp only [contractionOperator_wedgeOperator_apply, wedgeOperator_contractionOperator_apply,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

/-- **The Laplacian identity on relative cochains of degree `0`**:
`∑_r (ι_r ε_r f)(y) = (Ω_B - Ω_A) f(y)`. -/
theorem sum_laplacian_apply_zero (hρ : ∀ x, ρ x = A x + B x)
    (hAB : ∀ x y, A x * B y = B y * A x) (f : sl (Fin n) ℂ [⋀^Fin 0]→ₗ[ℂ] M)
    (hf : f ∈ relativeCochains ρ (specialUnitaryCompactLie n p) 0) (y : Fin 0 → sl (Fin n) ℂ) :
    ∑ r, contractionOperator (laplacianContractionFamily n p A B r) (slCasimirLeft ℂ (Fin n))
        (wedgeOperator (laplacianWedgeFamily n p A B r) f) y =
      slCasimir B (f y) - slCasimir A (f y) := by
  have h2 := sum_laplacianFamily_commutator_cochain n p A B ρ f hf y
  simp only [hρ, LinearMap.add_apply, Finset.univ_eq_empty, Finset.sum_empty,
    Finset.sum_const_zero, sub_self] at h2
  rw [← sum_laplacianFamily_casimir n p A B hAB (f y), ← h2, add_zero]
  simp only [contractionOperator_wedgeOperator_apply, Finset.univ_eq_empty, Finset.sum_empty,
    sub_zero]

end Laplacian

/-! ## Coefficients in a tensor product `V ⊗ F` -/

section Tensor

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {F : Type*} [AddCommGroup F] [Module ℂ F]

variable (F) in
/-- The action `x ↦ π(x) ⊗ 1` on `V ⊗ F`. -/
def rTensorLieHom (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) : L →ₗ⁅ℂ⁆ Module.End ℂ (V ⊗[ℂ] F) where
  toFun x := (π x).rTensor F
  map_add' x y := by simp only [map_add, LinearMap.rTensor_add]
  map_smul' c x := by simp only [map_smul, LinearMap.rTensor_smul, RingHom.id_apply]
  map_lie' {x y} := by
    apply TensorProduct.ext'
    intro v w
    simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, Module.End.mul_apply,
      LinearMap.sub_apply, LinearMap.rTensor_tmul, TensorProduct.sub_tmul]

variable (V) in
/-- The action `x ↦ 1 ⊗ σ(x)` on `V ⊗ F`. -/
def lTensorLieHom (σ : L →ₗ⁅ℂ⁆ Module.End ℂ F) : L →ₗ⁅ℂ⁆ Module.End ℂ (V ⊗[ℂ] F) where
  toFun x := (σ x).lTensor V
  map_add' x y := by simp only [map_add, LinearMap.lTensor_add]
  map_smul' c x := by simp only [map_smul, LinearMap.lTensor_smul, RingHom.id_apply]
  map_lie' {x y} := by
    apply TensorProduct.ext'
    intro v w
    simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, Module.End.mul_apply,
      LinearMap.sub_apply, LinearMap.lTensor_tmul, TensorProduct.tmul_sub]

theorem rTensorLieHom_apply (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (x : L) :
    rTensorLieHom F π x = (π x).rTensor F :=
  rfl

theorem lTensorLieHom_apply (σ : L →ₗ⁅ℂ⁆ Module.End ℂ F) (x : L) :
    lTensorLieHom V σ x = (σ x).lTensor V :=
  rfl

/-- The tensor product action is the sum of the two commuting actions. -/
theorem lieTensorRepresentation_apply_eq_add (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (σ : L →ₗ⁅ℂ⁆ Module.End ℂ F) (x : L) :
    lieTensorRepresentation π σ x = rTensorLieHom F π x + lTensorLieHom V σ x :=
  rfl

theorem rTensorLieHom_mul_lTensorLieHom (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (σ : L →ₗ⁅ℂ⁆ Module.End ℂ F) (x y : L) :
    rTensorLieHom F π x * lTensorLieHom V σ y = lTensorLieHom V σ y * rTensorLieHom F π x := by
  apply TensorProduct.ext'
  intro v w
  simp only [Module.End.mul_apply, rTensorLieHom_apply, lTensorLieHom_apply,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]

theorem slCasimir_rTensorLieHom {m : Type*} [Fintype m] [DecidableEq m]
    (π : sl m ℂ →ₗ⁅ℂ⁆ Module.End ℂ V) :
    slCasimir (rTensorLieHom F π) = (slCasimir π).rTensor F := by
  apply TensorProduct.ext'
  intro v w
  simp only [slCasimir, casimirOperator_apply, rTensorLieHom_apply, LinearMap.rTensor_tmul,
    TensorProduct.sum_tmul]

theorem slCasimir_lTensorLieHom {m : Type*} [Fintype m] [DecidableEq m]
    (σ : sl m ℂ →ₗ⁅ℂ⁆ Module.End ℂ F) :
    slCasimir (lTensorLieHom V σ) = (slCasimir σ).lTensor V := by
  apply TensorProduct.ext'
  intro v w
  simp only [slCasimir, casimirOperator_apply, lTensorLieHom_apply, LinearMap.lTensor_tmul,
    TensorProduct.tmul_sum]

/-- `ℓ ⊗ 1 : V ⊗ F → F` for a linear functional `ℓ` on `V`. -/
def functionalTensor (ℓ : V →ₗ[ℂ] ℂ) : V ⊗[ℂ] F →ₗ[ℂ] F :=
  TensorProduct.lid ℂ F ∘ₗ ℓ.rTensor F

theorem functionalTensor_lTensor (ℓ : V →ₗ[ℂ] ℂ) (g : Module.End ℂ F) (t : V ⊗[ℂ] F) :
    functionalTensor ℓ (g.lTensor V t) = g (functionalTensor ℓ t) := by
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    simp only [functionalTensor, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_smul]
  | add s t hs ht => simp only [map_add, hs, ht]

/-- A tensor killed by every `ℓ ⊗ 1` is zero. -/
theorem eq_zero_of_forall_functionalTensor_eq_zero (t : V ⊗[ℂ] F)
    (ht : ∀ ℓ : V →ₗ[ℂ] ℂ, functionalTensor ℓ t = 0) : t = 0 := by
  classical
  apply (TensorProduct.equivFinsuppOfBasisLeft (Module.Basis.ofVectorSpace ℂ V)).injective
  ext i
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  exact ht _

/-! ### The tensor product of two inner products -/

/-- The sesquilinear form `⟨v ⊗ w, v' ⊗ w'⟩ = b(v, v') h(w, w')` on `V ⊗ F`, the inner product
of the tensor product of the inner product spaces `(V, b)` and `(F, h)`. -/
def tensorInnerForm (b : InnerProductSpace.Core ℂ V) (h : InnerProductSpace.Core ℂ F) :
    V ⊗[ℂ] F →ₗ⋆[ℂ] V ⊗[ℂ] F →ₗ[ℂ] ℂ :=
  letI : NormedAddCommGroup V := b.toNormedAddCommGroup
  letI : InnerProductSpace ℂ V := InnerProductSpace.ofCore b.toCore
  letI : NormedAddCommGroup F := h.toNormedAddCommGroup
  letI : InnerProductSpace ℂ F := InnerProductSpace.ofCore h.toCore
  innerₛₗ ℂ

theorem tensorInnerForm_tmul (b : InnerProductSpace.Core ℂ V) (h : InnerProductSpace.Core ℂ F)
    (v v' : V) (w w' : F) :
    tensorInnerForm b h (v ⊗ₜ w) (v' ⊗ₜ w') = b.inner v v' * h.inner w w' :=
  rfl

theorem tensorInnerForm_conj (b : InnerProductSpace.Core ℂ V) (h : InnerProductSpace.Core ℂ F)
    (z z' : V ⊗[ℂ] F) :
    starRingEnd ℂ (tensorInnerForm b h z z') = tensorInnerForm b h z' z := by
  let _ : NormedAddCommGroup V := b.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore b.toCore
  let _ : NormedAddCommGroup F := h.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ F := InnerProductSpace.ofCore h.toCore
  exact inner_conj_symm z' z

theorem tensorInnerForm_re_nonneg (b : InnerProductSpace.Core ℂ V)
    (h : InnerProductSpace.Core ℂ F) (z : V ⊗[ℂ] F) :
    0 ≤ (tensorInnerForm b h z z).re := by
  let _ : NormedAddCommGroup V := b.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore b.toCore
  let _ : NormedAddCommGroup F := h.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ F := InnerProductSpace.ofCore h.toCore
  exact inner_self_nonneg (𝕜 := ℂ) (x := z)

theorem tensorInnerForm_definite (b : InnerProductSpace.Core ℂ V)
    (h : InnerProductSpace.Core ℂ F) (z : V ⊗[ℂ] F) (hz : (tensorInnerForm b h z z).re ≤ 0) :
    z = 0 := by
  let _ : NormedAddCommGroup V := b.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore b.toCore
  let _ : NormedAddCommGroup F := h.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ F := InnerProductSpace.ofCore h.toCore
  exact (re_inner_self_nonpos (𝕜 := ℂ) (x := z)).mp hz

/-- If `g'` is the `b`-adjoint of `g`, then `g' ⊗ 1` is the adjoint of `g ⊗ 1`. -/
theorem tensorInnerForm_rTensor (b : InnerProductSpace.Core ℂ V)
    (h : InnerProductSpace.Core ℂ F) (g g' : Module.End ℂ V)
    (hg : ∀ v v', b.inner (g v) v' = b.inner v (g' v')) (z z' : V ⊗[ℂ] F) :
    tensorInnerForm b h (g.rTensor F z) z' = tensorInnerForm b h z (g'.rTensor F z') := by
  induction z using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul v w =>
    induction z' using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul v' w' =>
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, tensorInnerForm_tmul,
        tensorInnerForm_tmul, hg]

/-- If `g'` is the `h`-adjoint of `g`, then `1 ⊗ g'` is the adjoint of `1 ⊗ g`. -/
theorem tensorInnerForm_lTensor (b : InnerProductSpace.Core ℂ V)
    (h : InnerProductSpace.Core ℂ F) (g g' : Module.End ℂ F)
    (hg : ∀ w w', h.inner (g w) w' = h.inner w (g' w')) (z z' : V ⊗[ℂ] F) :
    tensorInnerForm b h (g.lTensor V z) z' = tensorInnerForm b h z (g'.lTensor V z') := by
  induction z using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
  | tmul v w =>
    induction z' using TensorProduct.inductionOn with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul v' w' =>
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, tensorInnerForm_tmul,
        tensorInnerForm_tmul, hg]

end Tensor

/-! ## Unitarity and the matrix units -/

section Unitarity

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

open Langlands.FiniteTensor.InvariantPositiveFormProof (core_inner_add_right
  core_inner_smul_right)

theorem core_inner_neg_right (b : InnerProductSpace.Core ℂ V) (x y : V) :
    b.inner x (-y) = -b.inner x y := by
  rw [← neg_one_smul ℂ y, core_inner_smul_right, neg_one_mul]

/-- `b(z u + w u', v) = z̄ b(u, v) + w̄ b(u', v)`. -/
theorem core_inner_smul_add_smul (b : InnerProductSpace.Core ℂ V) (z w : ℂ) (u u' v : V) :
    b.inner (z • u + w • u') v = star z * b.inner u v + star w * b.inner u' v := by
  rw [b.add_left, b.smul_left, b.smul_left]
  rfl

theorem core_inner_smul_add_smul_right (b : InnerProductSpace.Core ℂ V) (z w : ℂ) (u u' v : V) :
    b.inner v (z • u + w • u') = z * b.inner v u + w * b.inner v u' := by
  rw [core_inner_add_right, core_inner_smul_right, core_inner_smul_right]

theorem diagonal_mul_single' {m : Type*} [Fintype m] [DecidableEq m] (d : m → ℂ) (a c : m)
    (z : ℂ) : Matrix.diagonal d * Matrix.single a c z = Matrix.single a c (d a * z) := by
  ext r s
  rw [Matrix.diagonal_mul, Matrix.single_apply, Matrix.single_apply]
  split_ifs with h
  · rw [h.1]
  · rw [mul_zero]

theorem single_mul_diagonal' {m : Type*} [Fintype m] [DecidableEq m] (d : m → ℂ) (a c : m)
    (z : ℂ) : Matrix.single a c z * Matrix.diagonal d = Matrix.single a c (z * d c) := by
  ext r s
  rw [Matrix.mul_diagonal, Matrix.single_apply, Matrix.single_apply]
  split_ifs with h
  · rw [h.2]
  · rw [zero_mul]

/-- `z E_{ac} + z̄ E_{ca}` satisfies `Xᴴ D + D X = 0` for a diagonal `D` with `D_a = -D_c`. -/
theorem single_add_single_conjTranspose_mul_diagonal {m : Type*} [Fintype m] [DecidableEq m]
    (d : m → ℂ) {a c : m} (hd : d a + d c = 0) (z : ℂ) :
    (Matrix.single a c z + Matrix.single c a (star z))ᴴ * Matrix.diagonal d +
      Matrix.diagonal d * (Matrix.single a c z + Matrix.single c a (star z)) = 0 := by
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_single, Matrix.conjTranspose_single,
    star_star, add_mul, mul_add, single_mul_diagonal', single_mul_diagonal',
    diagonal_mul_single', diagonal_mul_single']
  have e1 : z * d c + d a * z = 0 := by linear_combination z * hd
  have e2 : star z * d a + d c * star z = 0 := by linear_combination (star z) * hd
  calc _ = Matrix.single a c (z * d c + d a * z) +
        Matrix.single c a (star z * d a + d c * star z) := by
          rw [Matrix.single_add, Matrix.single_add]; abel
    _ = 0 := by rw [e1, e2, Matrix.single_zero, Matrix.single_zero, add_zero]

/-- `z E_{ac} - z̄ E_{ca}` is skew-Hermitian. -/
theorem single_sub_single_conjTranspose {m : Type*} [DecidableEq m] (a c : m) (z : ℂ) :
    (Matrix.single a c z + Matrix.single c a (-star z))ᴴ =
      -(Matrix.single a c z + Matrix.single c a (-star z)) := by
  have hneg : ∀ (i j : m) (x : ℂ), Matrix.single i j (-x) = -Matrix.single i j x := fun i j x => by
    rw [eq_neg_iff_add_eq_zero, ← Matrix.single_add, neg_add_cancel, Matrix.single_zero]
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_single, Matrix.conjTranspose_single,
    star_neg, star_star, hneg, hneg]
  abel

variable (n p : ℕ)

theorem val_smul_slCasimirLeft_add {a c : Fin n} (hac : a ≠ c) (z w : ℂ) :
    ((z • slCasimirLeft ℂ (Fin n) (a, c) + w • slCasimirLeft ℂ (Fin n) (c, a) : sl (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ) = Matrix.single a c z + Matrix.single c a w := by
  change z • (slCasimirLeft ℂ (Fin n) (a, c) : Matrix (Fin n) (Fin n) ℂ) +
    w • (slCasimirLeft ℂ (Fin n) (c, a) : Matrix (Fin n) (Fin n) ℂ) = _
  rw [val_slCasimirLeft_of_ne n hac, val_slCasimirLeft_of_ne n hac.symm, Matrix.smul_single,
    Matrix.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one]

/-- **Matrix units and an `𝔰𝔲(p, n - p)`-skew form.** If `b(π(X) v, w) + b(v, π(X) w) = 0` for
every `X` with `Xᴴ J + J X = 0`, then `b(π(E_{ac}) v, w) = -b(v, π(E_{ca}) w)` for `a`, `c` in
different blocks. -/
theorem inner_matrixUnit_offBlock (b : InnerProductSpace.Core ℂ V)
    (π : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hb : ∀ X : sl (Fin n) ℂ, (X : Matrix (Fin n) (Fin n) ℂ)ᴴ * Langlands.Shimura.signatureMatrix n p +
        Langlands.Shimura.signatureMatrix n p * (X : Matrix (Fin n) (Fin n) ℂ) = 0 →
      ∀ v w : V, b.inner (π X v) w + b.inner v (π X w) = 0)
    {a c : Fin n} (hac : (a : ℕ) < p ∧ p ≤ (c : ℕ) ∨ (c : ℕ) < p ∧ p ≤ (a : ℕ)) (v w : V) :
    b.inner (π (slCasimirLeft ℂ (Fin n) (a, c)) v) w =
      -b.inner v (π (slCasimirLeft ℂ (Fin n) (c, a)) w) := by
  have hne : a ≠ c := by rintro rfl; omega
  have hd : (if (a : ℕ) < p then (1 : ℂ) else -1) + (if (c : ℕ) < p then 1 else -1) = 0 := by
    rcases hac with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 : ¬ (c : ℕ) < p := by omega
      simp only [h1, h3, ↓reduceIte]
      ring
    · have h3 : ¬ (a : ℕ) < p := by omega
      simp only [h1, h3, ↓reduceIte]
      ring
  have key : ∀ z : ℂ, star z * b.inner (π (slCasimirLeft ℂ (Fin n) (a, c)) v) w +
      z * b.inner (π (slCasimirLeft ℂ (Fin n) (c, a)) v) w +
      (z * b.inner v (π (slCasimirLeft ℂ (Fin n) (a, c)) w) +
        star z * b.inner v (π (slCasimirLeft ℂ (Fin n) (c, a)) w)) = 0 := by
    intro z
    have hX := single_add_single_conjTranspose_mul_diagonal
      (fun i : Fin n => if (i : ℕ) < p then (1 : ℂ) else -1) hd z
    rw [← val_smul_slCasimirLeft_add n hne] at hX
    have h := hb _ hX v w
    rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      core_inner_smul_add_smul, core_inner_smul_add_smul_right, star_star] at h
    exact h
  have h1 := key 1
  have h2 := key Complex.I
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  rw [star_one] at h1
  rw [hI] at h2
  set α := b.inner (π (slCasimirLeft ℂ (Fin n) (a, c)) v) w
  set β := b.inner (π (slCasimirLeft ℂ (Fin n) (c, a)) v) w
  set γ := b.inner v (π (slCasimirLeft ℂ (Fin n) (a, c)) w)
  set δ := b.inner v (π (slCasimirLeft ℂ (Fin n) (c, a)) w)
  linear_combination (h1 + Complex.I * h2) / 2 + (α - β - γ + δ) / 2 * Complex.I_sq

/-- **Matrix units and an `𝔰𝔲(n)`-skew form.** If `h(σ(X) u, w) + h(u, σ(X) w) = 0` for every
skew-Hermitian `X`, then `h(σ(E_{ac}) u, w) = h(u, σ(E_{ca}) w)` for `a ≠ c`. -/
theorem inner_matrixUnit_skew (h : InnerProductSpace.Core ℂ V)
    (σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hh : ∀ X : sl (Fin n) ℂ,
      (X : Matrix (Fin n) (Fin n) ℂ)ᴴ = -(X : Matrix (Fin n) (Fin n) ℂ) →
      ∀ u w : V, h.inner (σ X u) w + h.inner u (σ X w) = 0)
    {a c : Fin n} (hne : a ≠ c) (u w : V) :
    h.inner (σ (slCasimirLeft ℂ (Fin n) (a, c)) u) w =
      h.inner u (σ (slCasimirLeft ℂ (Fin n) (c, a)) w) := by
  have key : ∀ z : ℂ, star z * h.inner (σ (slCasimirLeft ℂ (Fin n) (a, c)) u) w +
      star (-star z) * h.inner (σ (slCasimirLeft ℂ (Fin n) (c, a)) u) w +
      (z * h.inner u (σ (slCasimirLeft ℂ (Fin n) (a, c)) w) +
        (-star z) * h.inner u (σ (slCasimirLeft ℂ (Fin n) (c, a)) w)) = 0 := by
    intro z
    have hX := single_sub_single_conjTranspose a c z
    rw [← val_smul_slCasimirLeft_add n hne] at hX
    have h0 := hh _ hX u w
    rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      core_inner_smul_add_smul, core_inner_smul_add_smul_right] at h0
    exact h0
  have h1 := key 1
  have h2 := key Complex.I
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  rw [star_one, star_neg, star_one] at h1
  rw [hI, neg_neg, hI] at h2
  set α := h.inner (σ (slCasimirLeft ℂ (Fin n) (a, c)) u) w
  set β := h.inner (σ (slCasimirLeft ℂ (Fin n) (c, a)) u) w
  set γ := h.inner u (σ (slCasimirLeft ℂ (Fin n) (a, c)) w)
  set δ := h.inner u (σ (slCasimirLeft ℂ (Fin n) (c, a)) w)
  linear_combination (h1 + Complex.I * h2) / 2 + (α + β - γ - δ) / 2 * Complex.I_sq

end Unitarity

/-! ## The vanishing of relative cochains -/

section Vanishing

/-- **`S_r` is the adjoint family of `T_r`** for the tensor product of an
`𝔰𝔲(p, n - p)`-skew inner product `b` on `V` and an `𝔰𝔲(n)`-skew inner product `h` on `F`,
with `A = π ⊗ 1` and `B = 1 ⊗ σ`. -/
theorem tensorInnerForm_laplacianFamily (n p : ℕ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    {F : Type*} [AddCommGroup F] [Module ℂ F] (b : InnerProductSpace.Core ℂ V)
    (h : InnerProductSpace.Core ℂ F) (π : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ F)
    (hb : ∀ X : sl (Fin n) ℂ,
      (X : Matrix (Fin n) (Fin n) ℂ)ᴴ * Langlands.Shimura.signatureMatrix n p +
        Langlands.Shimura.signatureMatrix n p * (X : Matrix (Fin n) (Fin n) ℂ) = 0 →
      ∀ v w : V, b.inner (π X v) w + b.inner v (π X w) = 0)
    (hh : ∀ X : sl (Fin n) ℂ,
      (X : Matrix (Fin n) (Fin n) ℂ)ᴴ = -(X : Matrix (Fin n) (Fin n) ℂ) →
      ∀ u w : F, h.inner (σ X u) w + h.inner u (σ X w) = 0)
    (r : Fin 4) (β : Fin n × Fin n) (z z' : V ⊗[ℂ] F) :
    tensorInnerForm b h (laplacianWedgeFamily n p (rTensorLieHom F π) (lTensorLieHom V σ) r
        (slCasimirLeft ℂ (Fin n) β) z) z' =
      tensorInnerForm b h z (laplacianContractionFamily n p (rTensorLieHom F π)
        (lTensorLieHom V σ) r β z') := by
  revert r
  obtain ⟨a, c⟩ := β
  have hR : slCasimirRight ℂ (Fin n) (a, c) = slCasimirLeft ℂ (Fin n) (c, a) := rfl
  have hA : ∀ {X Y : sl (Fin n) ℂ}, (∀ v v', b.inner (π X v) v' = -b.inner v (π Y v')) →
      tensorInnerForm b h (rTensorLieHom F π X z) z' =
        tensorInnerForm b h z ((-rTensorLieHom F π Y) z') := by
    intro X Y hXY
    rw [rTensorLieHom_apply, rTensorLieHom_apply, ← LinearMap.rTensor_neg]
    exact tensorInnerForm_rTensor b h _ _ (fun v v' => by
      rw [LinearMap.neg_apply, core_inner_neg_right]; exact hXY v v') z z'
  have hB : ∀ {X Y : sl (Fin n) ℂ}, (∀ w w', h.inner (σ X w) w' = h.inner w (σ Y w')) →
      tensorInnerForm b h (lTensorLieHom V σ X z) z' =
        tensorInnerForm b h z (lTensorLieHom V σ Y z') := by
    intro X Y hXY
    rw [lTensorLieHom_apply, lTensorLieHom_apply]
    exact tensorInnerForm_lTensor b h _ _ hXY z z'
  refine Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_succ.2 ⟨?_,
    Fin.forall_fin_succ.2 ⟨?_, fun r => r.elim0⟩⟩⟩⟩ <;>
    simp only [laplacianWedgeFamily, laplacianContractionFamily, Matrix.cons_val_zero,
      Matrix.cons_val_succ, LinearMap.coe_comp, Function.comp_apply, LieHom.coe_toLinearMap, hR,
      specialUnitaryUpperBlock_slCasimirLeft, specialUnitaryLowerBlock_slCasimirLeft]
  all_goals
    split_ifs with hac
    swap
    · simp only [map_zero, LinearMap.zero_apply, neg_zero]
  · exact hA (inner_matrixUnit_offBlock n p b π hb (Or.inl hac))
  · exact hA (inner_matrixUnit_offBlock n p b π hb (Or.inr hac))
  · exact hB (inner_matrixUnit_skew n h σ hh (by rintro rfl; omega))
  · exact hB (inner_matrixUnit_skew n h σ hh (by rintro rfl; omega))

/-- **From the harmonic statement to `V ⊗ F`-valued forms.** Assume
`SpecialUnitaryRegularHarmonicStatement`, let `p ≤ n`, and let `σ` be a finite-dimensional
irreducible representation of `𝔰𝔩_n(ℂ)` on `F` with regular highest weight. If a
`V ⊗ F`-valued form `f` vanishes when an argument lies in `𝔨`, is killed by `1 ⊗ ∂`, `1 ⊗ ∂̄`
and by the two contractions of `SpecialUnitaryRegularHarmonicStatement` (tensored with `V`),
and its degree is not `p (n - p)`, then `f = 0`: apply the statement to `(ℓ ⊗ 1) ∘ f` for
every linear functional `ℓ` on `V`. -/
theorem eq_zero_of_specialUnitaryRegularHarmonic (hK : SpecialUnitaryRegularHarmonicStatement)
    {n p : ℕ} (hp : p ≤ n) {V : Type*} [AddCommGroup V] [Module ℂ V] {F : Type}
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ F) (hσ : IsIrreducibleLieRepresentation σ)
    (hreg : HasRegularHighestWeight n σ) {i : ℕ} (hi : i ≠ p * (n - p))
    (f : sl (Fin n) ℂ [⋀^Fin i]→ₗ[ℂ] V ⊗[ℂ] F)
    (hf : ∀ (x : Fin i → sl (Fin n) ℂ) (j : Fin i), x j ∈ specialUnitaryCompactLie n p →
      f x = 0)
    (hε2 : ∀ x : Fin (i + 1) → sl (Fin n) ℂ, ∑ j : Fin (i + 1), ((-1 : ℤ) ^ (j : ℕ)) •
      (σ (specialUnitaryUpperBlock n p (x j))).lTensor V (f (Fin.removeNth j x)) = 0)
    (hε3 : ∀ x : Fin (i + 1) → sl (Fin n) ℂ, ∑ j : Fin (i + 1), ((-1 : ℤ) ^ (j : ℕ)) •
      (σ (specialUnitaryLowerBlock n p (x j))).lTensor V (f (Fin.removeNth j x)) = 0)
    (hι2 : ∀ (x : Fin i → sl (Fin n) ℂ) (m : Fin i), ∑ β,
      (σ (specialUnitaryLowerBlock n p (slCasimirRight ℂ (Fin n) β))).lTensor V
        (f (Function.update x m (slCasimirLeft ℂ (Fin n) β))) = 0)
    (hι3 : ∀ (x : Fin i → sl (Fin n) ℂ) (m : Fin i), ∑ β,
      (σ (specialUnitaryUpperBlock n p (slCasimirRight ℂ (Fin n) β))).lTensor V
        (f (Function.update x m (slCasimirLeft ℂ (Fin n) β))) = 0) :
    f = 0 := by
  ext x
  rw [zero_apply]
  refine eq_zero_of_forall_functionalTensor_eq_zero _ fun ℓ => ?_
  have hfℓ := hK n p hp σ hσ hreg i hi ((functionalTensor ℓ).compAlternatingMap f) ?_ ?_ ?_ ?_ ?_
  · rw [← LinearMap.compAlternatingMap_apply, hfℓ, zero_apply]
  · intro x j hx
    rw [LinearMap.compAlternatingMap_apply, hf x j hx, map_zero]
  · intro x
    have := congrArg (functionalTensor ℓ) (hε2 x)
    simpa only [map_sum, map_zsmul, functionalTensor_lTensor, map_zero,
      LinearMap.compAlternatingMap_apply] using this
  · intro x
    have := congrArg (functionalTensor ℓ) (hε3 x)
    simpa only [map_sum, map_zsmul, functionalTensor_lTensor, map_zero,
      LinearMap.compAlternatingMap_apply] using this
  · intro x m
    have := congrArg (functionalTensor ℓ) (hι2 x m)
    simp only [map_sum, functionalTensor_lTensor, map_zero] at this
    refine Eq.trans ?_ this
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [show slCasimirRight ℂ (Fin n) (a, c) = slCasimirLeft ℂ (Fin n) (c, a) from rfl,
      specialUnitaryLowerBlock_slCasimirLeft]
    split_ifs
    · rfl
    · rw [map_zero, LinearMap.zero_apply]
  · intro x m
    have := congrArg (functionalTensor ℓ) (hι3 x m)
    simp only [map_sum, functionalTensor_lTensor, map_zero] at this
    refine Eq.trans ?_ this
    conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [show slCasimirRight ℂ (Fin n) (c, a) = slCasimirLeft ℂ (Fin n) (a, c) from rfl,
      specialUnitaryUpperBlock_slCasimirLeft]
    split_ifs
    · rfl
    · rw [map_zero, LinearMap.zero_apply]

/-- **Vanishing of relative cochains with coefficients in `V ⊗ F`.** Assume
`SpecialUnitaryRegularHarmonicStatement` and `p ≤ n`. Let `π` be a representation of
`𝔰𝔩_n(ℂ)` on `V` with an `𝔰𝔲(p, n - p)`-skew inner product, and `σ` a finite-dimensional
irreducible representation of `𝔰𝔩_n(ℂ)` on `F` with regular highest weight and an
`𝔰𝔲(n)`-skew inner product. If the Casimir operators `Ω_{1 ⊗ σ}` and `Ω_{π ⊗ 1}` agree on
`V ⊗ F`, then every relative cochain of `π ⊗ σ` of degree `i ≠ p (n - p)` is zero: it is
harmonic for the four operators of the Laplacian argument, hence killed by `1 ⊗ ∂`, `1 ⊗ ∂̄`
and the two contractions, hence zero by `eq_zero_of_specialUnitaryRegularHarmonic`. -/
theorem relativeCochains_lieTensorRepresentation_eq_bot
    (hK : SpecialUnitaryRegularHarmonicStatement) {n p : ℕ} (hp : p ≤ n) {V : Type*}
    [AddCommGroup V] [Module ℂ V] (π : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)
    (b : InnerProductSpace.Core ℂ V)
    (hb : ∀ X : sl (Fin n) ℂ,
      (X : Matrix (Fin n) (Fin n) ℂ)ᴴ * Langlands.Shimura.signatureMatrix n p +
        Langlands.Shimura.signatureMatrix n p * (X : Matrix (Fin n) (Fin n) ℂ) = 0 →
      ∀ v w : V, b.inner (π X v) w + b.inner v (π X w) = 0)
    {F : Type} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    (σ : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ F) (hσ : IsIrreducibleLieRepresentation σ)
    (hreg : HasRegularHighestWeight n σ) (h : InnerProductSpace.Core ℂ F)
    (hh : ∀ X : sl (Fin n) ℂ,
      (X : Matrix (Fin n) (Fin n) ℂ)ᴴ = -(X : Matrix (Fin n) (Fin n) ℂ) →
      ∀ u w : F, h.inner (σ X u) w + h.inner u (σ X w) = 0)
    (hΩ : ∀ t, slCasimir (lTensorLieHom V σ) t - slCasimir (rTensorLieHom F π) t = 0)
    {i : ℕ} (hi : i ≠ p * (n - p)) :
    relativeCochains (lieTensorRepresentation π σ) (specialUnitaryCompactLie n p) i = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  have hTS := tensorInnerForm_laplacianFamily n p b h π σ hb hh
  have hE : ∀ x : sl (Fin n) ℂ, ∃ c : Fin n × Fin n → ℂ,
      x = ∑ β, c β • slCasimirLeft ℂ (Fin n) β :=
    fun x => ⟨_, eq_sum_smul_slCasimirLeft n x⟩
  have hAB : ∀ x y, rTensorLieHom F π x * lTensorLieHom V σ y =
      lTensorLieHom V σ y * rTensorLieHom F π x := rTensorLieHom_mul_lTensorLieHom π σ
  have hρ : ∀ x, lieTensorRepresentation π σ x = rTensorLieHom F π x + lTensorLieHom V σ x :=
    fun x => rfl
  have hε2 : ∀ {j : ℕ} (g : sl (Fin n) ℂ [⋀^Fin j]→ₗ[ℂ] V ⊗[ℂ] F),
      wedgeOperator (laplacianWedgeFamily n p (rTensorLieHom F π) (lTensorLieHom V σ) 2) g = 0 →
      ∀ x : Fin (j + 1) → sl (Fin n) ℂ, ∑ k : Fin (j + 1), ((-1 : ℤ) ^ (k : ℕ)) •
        (σ (specialUnitaryUpperBlock n p (x k))).lTensor V (g (Fin.removeNth k x)) = 0 := by
    intro j g hg x
    have := congrArg (fun φ : sl (Fin n) ℂ [⋀^Fin (j + 1)]→ₗ[ℂ] V ⊗[ℂ] F => φ x) hg
    simpa only [wedgeOperator_apply, laplacianWedgeFamily, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      LinearMap.coe_comp, Function.comp_apply, LieHom.coe_toLinearMap, lTensorLieHom_apply,
      zero_apply] using this
  have hε3 : ∀ {j : ℕ} (g : sl (Fin n) ℂ [⋀^Fin j]→ₗ[ℂ] V ⊗[ℂ] F),
      wedgeOperator (laplacianWedgeFamily n p (rTensorLieHom F π) (lTensorLieHom V σ) 3) g = 0 →
      ∀ x : Fin (j + 1) → sl (Fin n) ℂ, ∑ k : Fin (j + 1), ((-1 : ℤ) ^ (k : ℕ)) •
        (σ (specialUnitaryLowerBlock n p (x k))).lTensor V (g (Fin.removeNth k x)) = 0 := by
    intro j g hg x
    have := congrArg (fun φ : sl (Fin n) ℂ [⋀^Fin (j + 1)]→ₗ[ℂ] V ⊗[ℂ] F => φ x) hg
    simpa only [wedgeOperator_apply, laplacianWedgeFamily, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      LinearMap.coe_comp, Function.comp_apply, LieHom.coe_toLinearMap, lTensorLieHom_apply,
      zero_apply] using this
  cases i with
  | zero =>
    have hlap : ∀ s : Fin 0 → Fin n × Fin n, ∑ r, contractionOperator
        (laplacianContractionFamily n p (rTensorLieHom F π) (lTensorLieHom V σ) r)
        (slCasimirLeft ℂ (Fin n))
        (wedgeOperator (laplacianWedgeFamily n p (rTensorLieHom F π) (lTensorLieHom V σ) r) f)
        (slCasimirLeft ℂ (Fin n) ∘ s) = 0 := fun s => by
      rw [sum_laplacian_apply_zero n p _ _ _ hρ hAB f hf]
      exact hΩ _
    have hε : ∀ r, wedgeOperator
        (laplacianWedgeFamily n p (rTensorLieHom F π) (lTensorLieHom V σ) r) f = 0 := fun r =>
      alternatingMap_eq_zero_of_apply_comp_eq_zero _ hE _
        (wedgeOperator_eq_zero_of_sum_laplacian_zero (tensorInnerForm b h) _ _ _ hTS
          (tensorInnerForm_re_nonneg b h) (tensorInnerForm_definite b h) f hlap r)
    exact eq_zero_of_specialUnitaryRegularHarmonic hK hp σ hσ hreg hi f hf.1
      (hε2 f (hε 2)) (hε3 f (hε 3)) (fun _ m => m.elim0) (fun _ m => m.elim0)
  | succ q =>
    have hlap : ∀ s : Fin (q + 1) → Fin n × Fin n, ∑ r, (contractionOperator
        (laplacianContractionFamily n p (rTensorLieHom F π) (lTensorLieHom V σ) r)
        (slCasimirLeft ℂ (Fin n))
        (wedgeOperator (laplacianWedgeFamily n p (rTensorLieHom F π) (lTensorLieHom V σ) r) f)
        (slCasimirLeft ℂ (Fin n) ∘ s) +
      wedgeOperator (laplacianWedgeFamily n p (rTensorLieHom F π) (lTensorLieHom V σ) r)
        (contractionOperator
          (laplacianContractionFamily n p (rTensorLieHom F π) (lTensorLieHom V σ) r)
          (slCasimirLeft ℂ (Fin n)) f) (slCasimirLeft ℂ (Fin n) ∘ s)) = 0 := fun s => by
      rw [sum_laplacian_apply n p _ _ _ hρ hAB f hf]
      exact hΩ _
    have hvan := fun r => wedgeOperator_eq_zero_of_sum_laplacian (tensorInnerForm b h) _ _ _ hTS
      (tensorInnerForm_conj b h) (tensorInnerForm_re_nonneg b h) (tensorInnerForm_definite b h)
      f hlap r
    have hε : ∀ r, wedgeOperator
        (laplacianWedgeFamily n p (rTensorLieHom F π) (lTensorLieHom V σ) r) f = 0 := fun r =>
      alternatingMap_eq_zero_of_apply_comp_eq_zero _ hE _ (hvan r).1
    have hι : ∀ r, contractionOperator
        (laplacianContractionFamily n p (rTensorLieHom F π) (lTensorLieHom V σ) r)
        (slCasimirLeft ℂ (Fin n)) f = 0 := fun r =>
      alternatingMap_eq_zero_of_apply_comp_eq_zero _ hE _ (hvan r).2
    refine eq_zero_of_specialUnitaryRegularHarmonic hK hp σ hσ hreg hi f hf.1
      (hε2 f (hε 2)) (hε3 f (hε 3)) (fun x m => ?_) (fun x m => ?_)
    · have := sum_apply_update_eq_zero_of_contractionOperator_eq_zero _ _ f (hι 2) x m
      simpa only [laplacianContractionFamily, Matrix.cons_val, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        lTensorLieHom_apply] using this
    · have := sum_apply_update_eq_zero_of_contractionOperator_eq_zero _ _ f (hι 3) x m
      simpa only [laplacianContractionFamily, Matrix.cons_val, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        lTensorLieHom_apply] using this

/-- **The cochain statement from the unitary trick and the harmonic statement.**
`SpecialLinearUnitaryTrickStatement` and `SpecialUnitaryRegularHarmonicStatement` imply
`SpecialUnitaryRegularCochainVanishingStatement`. -/
theorem specialUnitaryRegularCochainVanishing_of_unitaryTrick_of_harmonic
    (hP : SpecialLinearUnitaryTrickStatement) (hK : SpecialUnitaryRegularHarmonicStatement) :
    SpecialUnitaryRegularCochainVanishingStatement := by
  intro n p hp V _ _ ρ π _ _ _ hunit F _ _ _ σ hσ hreg c hcπ hcσ i hi
  obtain ⟨b, hb⟩ := hunit
  obtain ⟨h, hh⟩ := hP n σ hσ
  refine relativeCochains_lieTensorRepresentation_eq_bot hK hp π b.toInnerProductCore hb σ hσ
    hreg h hh (fun t => ?_) hi
  rw [slCasimir_lTensorLieHom, slCasimir_rTensorLieHom, hcπ, hcσ, sub_eq_zero]
  simp only [LinearMap.lTensor_smul, LinearMap.rTensor_smul, LinearMap.smul_apply,
    Module.End.one_eq_id, LinearMap.lTensor_id, LinearMap.rTensor_id]

/-- **The theorem of Vogan and Zuckerman for regular coefficients on `SU(p, n - p)`, from the
unitary trick and the harmonic statement.** -/
theorem specialUnitaryRegularVanishing_of_unitaryTrick_of_harmonic
    (hP : SpecialLinearUnitaryTrickStatement) (hK : SpecialUnitaryRegularHarmonicStatement) :
    SpecialUnitaryRegularVanishingStatement :=
  specialUnitaryRegularVanishing_of_cochainVanishing
    (specialUnitaryRegularCochainVanishing_of_unitaryTrick_of_harmonic hP hK)

end Vanishing

end Langlands.Archimedean
