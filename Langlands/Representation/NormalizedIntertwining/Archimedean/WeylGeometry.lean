import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic
import Langlands.Representation.NormalizedIntertwining.WeylRepresentativeGeometry
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviConjugationMeasure

/-! # Signed Weyl representatives of block permutations over `ℝ` and `ℂ` -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

variable {F : Type} [RCLike F] {n : ℕ}

variable (F) in
/-- The sign at coordinate `i` in the diagonal factor of a Tits lift. -/
def titsDiagonalEntry (τ : Equiv.Perm (Fin n)) (i : Fin n) : F :=
  (-1) ^ titsExponent τ i

@[simp]
theorem titsDiagonalEntry_mul_self (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    titsDiagonalEntry F τ i * titsDiagonalEntry F τ i = 1 := by
  simp [titsDiagonalEntry, ← mul_pow]

theorem star_titsDiagonalEntry (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    star (titsDiagonalEntry F τ i) = titsDiagonalEntry F τ i := by
  simp [titsDiagonalEntry]

/-- Conjugation by a Tits lift reindexes a matrix and multiplies each entry by the two signs at
its original row and column. -/
theorem titsLift_conj_entry (τ : Equiv.Perm (Fin n)) (g : Langlands.GeneralLinear n F)
    (i j : Fin n) :
    (titsLift F τ * g * (titsLift F τ)⁻¹) (τ i) (τ j) =
      titsDiagonalEntry F τ i * g i j * titsDiagonalEntry F τ j := by
  have h : titsLift F τ * g * (titsLift F τ)⁻¹ =
      permutation n F τ * (titsSign F τ * g * (titsSign F τ)⁻¹) *
        (permutation n F τ)⁻¹ := by
    unfold titsLift
    group
  rw [h, permutation_conjugate_entry]
  change (titsSign F τ * g * (titsSign F τ)⁻¹) (τ.symm (τ i)) (τ.symm (τ j)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  change ((Matrix.diagonal (titsDiagonalEntry F τ) * g.val) *
    Matrix.diagonal (titsDiagonalEntry F τ)) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Permutation matrices are unitary. -/
theorem permutation_mem_unitaryCompact (τ : Equiv.Perm (Fin n)) :
    permutation n F τ ∈ unitaryCompact F n := by
  change ((permutation n F τ : Langlands.GeneralLinear n F) : Matrix (Fin n) (Fin n) F) ∈
    Matrix.unitaryGroup (Fin n) F
  rw [Matrix.mem_unitaryGroup_iff']
  have hstar : star ((permutation n F τ : Langlands.GeneralLinear n F) :
      Matrix (Fin n) (Fin n) F) = (((permutation n F τ)⁻¹ : Langlands.GeneralLinear n F) :
        Matrix (Fin n) (Fin n) F) := by
    ext i j
    rw [Matrix.star_apply, permutation_inv]
    rw [permutation_entry, permutation_entry]
    by_cases h : τ i = j
    · have h' : τ⁻¹ j = i := by rw [← h]; simp
      simp [h, h']
    · have h' : ¬ τ.symm j = i := fun h' => h (by rw [← h']; simp)
      simp [h, h']
  rw [hstar]
  exact congrArg Units.val (inv_mul_cancel (permutation n F τ))

/-- The Tits sign matrices are unitary. -/
theorem titsSign_mem_unitaryCompact (τ : Equiv.Perm (Fin n)) :
    titsSign F τ ∈ unitaryCompact F n := by
  change ((titsSign F τ : Langlands.GeneralLinear n F) : Matrix (Fin n) (Fin n) F) ∈
    Matrix.unitaryGroup (Fin n) F
  rw [Matrix.mem_unitaryGroup_iff']
  change star (Matrix.diagonal fun j => (-1 : F) ^ titsExponent τ j) *
    Matrix.diagonal (fun j => (-1 : F) ^ titsExponent τ j) = 1
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext j
  simp [← mul_pow]

theorem titsLift_mem_unitaryCompact (τ : Equiv.Perm (Fin n)) :
    titsLift F τ ∈ unitaryCompact F n :=
  (unitaryCompact F n).mul_mem (permutation_mem_unitaryCompact τ) (titsSign_mem_unitaryCompact τ)

/-- The block Weyl representative is unitary. -/
theorem weylRepresentative_mem_unitaryCompact (B : BlockShape n) (σ : Equiv.Perm (Fin B.length)) :
    weylRepresentative F B σ ∈ unitaryCompact F n :=
  titsLift_mem_unitaryCompact _

/-- The representative for the reverse reordering is the Tits lift of the inverse coordinate
permutation. -/
theorem weylRepresentative_reverse (B : BlockShape n) (σ : Equiv.Perm (Fin B.length)) :
    weylRepresentative F (permutedShape B σ) σ⁻¹ = titsLift F (B.blockPermutation σ⁻¹).symm :=
  congrArg (titsLift F) (blockPermutation_permute_symm B σ⁻¹)

/-- The lift of the inverse permutation times the original lift is a diagonal sign matrix. -/
theorem titsLift_symm_mul_val (τ : Equiv.Perm (Fin n)) :
    (titsLift F τ.symm * titsLift F τ).val = Matrix.diagonal
      (fun i => titsDiagonalEntry F τ.symm (τ i) * titsDiagonalEntry F τ i) := by
  have h : titsLift F τ.symm * titsLift F τ =
      (permutation n F τ.symm * titsSign F τ.symm * permutation n F τ) * titsSign F τ := by
    simp only [titsLift, mul_assoc]
  rw [h]
  ext i j
  change (((permutation n F τ.symm * titsSign F τ.symm *
    permutation n F τ).val) * Matrix.diagonal (titsDiagonalEntry F τ)) i j = _
  rw [Matrix.mul_diagonal]
  change (permutation n F τ.symm * titsSign F τ.symm *
    permutation n F τ : Langlands.GeneralLinear n F) i j * titsDiagonalEntry F τ j = _
  rw [mul_permutation_entry, permutation_mul_entry]
  change Matrix.diagonal (titsDiagonalEntry F τ.symm) (τ i) (τ j) *
    titsDiagonalEntry F τ j = _
  by_cases hij : i = j
  · subst j
    simp
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (τ.injective.ne hij)]

/-- The product of the lift of the inverse permutation with the original lift squares to `1`. -/
theorem titsLift_symm_mul_self (τ : Equiv.Perm (Fin n)) :
    (titsLift F τ.symm * titsLift F τ) * (titsLift F τ.symm * titsLift F τ) = 1 := by
  apply Units.ext
  change (titsLift F τ.symm * titsLift F τ).val * (titsLift F τ.symm * titsLift F τ).val = 1
  rw [titsLift_symm_mul_val, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  rw [mul_mul_mul_comm, titsDiagonalEntry_mul_self, titsDiagonalEntry_mul_self, mul_one]

/-- The product `t = w_{σ⁻¹} w_σ` of the reverse and the forward representative. -/
def reverseWeylProduct (B : BlockShape n) (σ : Equiv.Perm (Fin B.length)) :
    Langlands.GeneralLinear n F :=
  weylRepresentative F (permutedShape B σ) σ⁻¹ * weylRepresentative F B σ

theorem reverseWeylProduct_mul_self (B : BlockShape n) (σ : Equiv.Perm (Fin B.length)) :
    reverseWeylProduct (F := F) B σ * reverseWeylProduct B σ = 1 := by
  rw [reverseWeylProduct, weylRepresentative_reverse]
  exact titsLift_symm_mul_self (B.blockPermutation σ⁻¹)

theorem reverseWeylProduct_mem_unitaryCompact (B : BlockShape n) (σ : Equiv.Perm (Fin B.length)) :
    reverseWeylProduct (F := F) B σ ∈ unitaryCompact F n :=
  (unitaryCompact F n).mul_mem (weylRepresentative_mem_unitaryCompact _ _)
    (weylRepresentative_mem_unitaryCompact _ _)

/-! ### Reading Levi elements in the permuted shape -/

section PermutedLevi

variable {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

/-- A Levi element of `B` read as a Levi element of the permuted shape `σB`: block `i` of the
result is block `σ⁻¹ i` of `m`. -/
def permutedLevi (m : B.Levi F) : (permutedShape B σ).Levi F := fun i => m (σ⁻¹ i)

theorem permutedLevi_mul (m m' : B.Levi F) :
    permutedLevi B σ (m * m') = permutedLevi B σ m * permutedLevi B σ m' := rfl

theorem permutedLevi_inv (m : B.Levi F) :
    permutedLevi B σ m⁻¹ = (permutedLevi B σ m)⁻¹ := rfl

theorem permutedLevi_surjective : Function.Surjective (permutedLevi (F := F) B σ) :=
  (Equiv.piCongrLeft' (fun j => Langlands.GeneralLinear (B.size j) F) σ).surjective

theorem weylRepresentative_conj_permutedLevi (m : B.Levi F) :
    weylRepresentative F B σ * B.leviEmbedding F m * (weylRepresentative F B σ)⁻¹ =
      (permutedShape B σ).leviEmbedding F (permutedLevi B σ m) :=
  weylRepresentative_conj_leviEmbedding B σ m

end PermutedLevi

end Langlands.NormalizedIntertwining.Archimedean
