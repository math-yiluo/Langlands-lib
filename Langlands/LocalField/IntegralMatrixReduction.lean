import Langlands.MathlibBase
import Langlands.Representation.AffineGeneric.Radical

/-!
# Integral matrices over a valued field and their reduction

Matrices over a field `F` with a valuation whose entries lie in the valuation ring, and their
entrywise reduction to the residue field. Only `irreducible_charpoly_of_reduce` assumes that
`F` is a nonarchimedean local field. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.IntegralMatrixReduction

open ValuativeRel Polynomial AffineGeneric

variable {F : Type*} [Field F] [ValuativeRel F]

local notation "v" => ValuativeRel.valuation F


section Matrices

variable {n : ℕ}

/-- All entries lie in the valuation ring. -/
def IsIntegralMatrix (M : Matrix (Fin n) (Fin n) F) : Prop := ∀ i j, v (M i j) ≤ 1

/-- All entries lie in the maximal ideal. -/
def IsSmallMatrix (M : Matrix (Fin n) (Fin n) F) : Prop := ∀ i j, v (M i j) < 1

theorem IsSmallMatrix.isIntegralMatrix {M : Matrix (Fin n) (Fin n) F} (h : IsSmallMatrix M) :
    IsIntegralMatrix M := fun i j => (h i j).le

theorem isIntegralMatrix_one : IsIntegralMatrix (1 : Matrix (Fin n) (Fin n) F) := by
  intro i j
  by_cases hij : i = j
  · subst hij; rw [Matrix.one_apply_eq, map_one]
  · rw [Matrix.one_apply_ne hij, map_zero]; exact zero_le

theorem IsIntegralMatrix.mul {M N : Matrix (Fin n) (Fin n) F} (hM : IsIntegralMatrix M)
    (hN : IsIntegralMatrix N) : IsIntegralMatrix (M * N) := by
  intro i j
  rw [Matrix.mul_apply]
  apply (Valuation.map_sum_le _ fun k _ => ?_)
  rw [Valuation.map_mul]
  exact mul_le_one' (hM i k) (hN k j)

theorem IsSmallMatrix.mul_integral {M N : Matrix (Fin n) (Fin n) F} (hM : IsSmallMatrix M)
    (hN : IsIntegralMatrix N) : IsSmallMatrix (M * N) := by
  intro i j
  rw [Matrix.mul_apply]
  apply (Valuation.map_sum_lt _ one_ne_zero fun k _ => ?_)
  rw [Valuation.map_mul]
  exact mul_lt_one_of_lt_of_le (hM i k) (hN k j)

theorem IsIntegralMatrix.mul_small {M N : Matrix (Fin n) (Fin n) F} (hM : IsIntegralMatrix M)
    (hN : IsSmallMatrix N) : IsSmallMatrix (M * N) := by
  intro i j
  rw [Matrix.mul_apply]
  apply (Valuation.map_sum_lt _ one_ne_zero fun k _ => ?_)
  rw [Valuation.map_mul, mul_comm]
  exact mul_lt_one_of_lt_of_le (hN k j) (hM i k)

theorem IsIntegralMatrix.add {M N : Matrix (Fin n) (Fin n) F} (hM : IsIntegralMatrix M)
    (hN : IsIntegralMatrix N) : IsIntegralMatrix (M + N) := fun i j =>
  (Valuation.map_add _ _ _).trans (max_le (hM i j) (hN i j))

theorem IsSmallMatrix.add {M N : Matrix (Fin n) (Fin n) F} (hM : IsSmallMatrix M)
    (hN : IsSmallMatrix N) : IsSmallMatrix (M + N) := fun i j =>
  (Valuation.map_add _ _ _).trans_lt (max_lt (hM i j) (hN i j))

theorem IsSmallMatrix.neg {M : Matrix (Fin n) (Fin n) F} (hM : IsSmallMatrix M) :
    IsSmallMatrix (-M) := fun i j => by simpa using hM i j

theorem IsIntegralMatrix.neg {M : Matrix (Fin n) (Fin n) F} (hM : IsIntegralMatrix M) :
    IsIntegralMatrix (-M) := fun i j => by simpa using hM i j

theorem IsSmallMatrix.sub {M N : Matrix (Fin n) (Fin n) F} (hM : IsSmallMatrix M)
    (hN : IsSmallMatrix N) : IsSmallMatrix (M - N) := by
  rw [sub_eq_add_neg]; exact hM.add hN.neg

theorem IsIntegralMatrix.sub {M N : Matrix (Fin n) (Fin n) F} (hM : IsIntegralMatrix M)
    (hN : IsIntegralMatrix N) : IsIntegralMatrix (M - N) := by
  rw [sub_eq_add_neg]; exact hM.add hN.neg

theorem IsIntegralMatrix.of_small_sub {M N : Matrix (Fin n) (Fin n) F}
    (h : IsSmallMatrix (M - N)) (hN : IsIntegralMatrix N) : IsIntegralMatrix M := by
  have := h.isIntegralMatrix.add hN
  simpa using this

theorem IsSmallMatrix.smul_integral {M : Matrix (Fin n) (Fin n) F} (hM : IsSmallMatrix M)
    {c : F} (hc : v c ≤ 1) : IsSmallMatrix (c • M) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul, Valuation.map_mul, mul_comm]
  exact mul_lt_one_of_lt_of_le (hM i j) hc

theorem IsIntegralMatrix.smul_small {M : Matrix (Fin n) (Fin n) F} (hM : IsIntegralMatrix M)
    {c : F} (hc : v c < 1) : IsSmallMatrix (c • M) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul, Valuation.map_mul]
  exact mul_lt_one_of_lt_of_le hc (hM i j)

theorem IsSmallMatrix.trace {M : Matrix (Fin n) (Fin n) F} (hM : IsSmallMatrix M) :
    v M.trace < 1 :=
  Valuation.map_sum_lt _ one_ne_zero fun i _ => hM i i

theorem IsIntegralMatrix.trace {M : Matrix (Fin n) (Fin n) F} (hM : IsIntegralMatrix M) :
    v M.trace ≤ 1 :=
  Valuation.map_sum_le _ fun i _ => hM i i

/-- The lift of an integral matrix to the valuation ring. -/
def toInteger (M : Matrix (Fin n) (Fin n) F) (hM : IsIntegralMatrix M) :
    Matrix (Fin n) (Fin n) 𝒪[F] :=
  Matrix.of fun i j => ⟨M i j, hM i j⟩

theorem toInteger_map (M : Matrix (Fin n) (Fin n) F) (hM : IsIntegralMatrix M) :
    (toInteger M hM).map (𝒪[F].subtype) = M := by
  ext i j; rfl

theorem toInteger_mul {M N : Matrix (Fin n) (Fin n) F} (hM : IsIntegralMatrix M)
    (hN : IsIntegralMatrix N) :
    toInteger (M * N) (hM.mul hN) = toInteger M hM * toInteger N hN := by
  refine Matrix.map_injective (f := 𝒪[F].subtype) Subtype.val_injective ?_
  change Matrix.map _ _ = Matrix.map _ _
  rw [Matrix.map_mul, toInteger_map, toInteger_map, toInteger_map]

/-- Entrywise reduction modulo the maximal ideal. -/
def reduce (M : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) (Residue F) :=
  M.map resOf

theorem reduce_eq_map (M : Matrix (Fin n) (Fin n) F) (hM : IsIntegralMatrix M) :
    reduce M = (toInteger M hM).map (IsLocalRing.residue 𝒪[F]) := by
  ext i j
  exact resOf_of_le_one (hM i j)

theorem reduce_mul {M N : Matrix (Fin n) (Fin n) F} (hM : IsIntegralMatrix M)
    (hN : IsIntegralMatrix N) : reduce (M * N) = reduce M * reduce N := by
  rw [reduce_eq_map _ (hM.mul hN), reduce_eq_map _ hM, reduce_eq_map _ hN, toInteger_mul hM hN,
    Matrix.map_mul]

theorem toInteger_one : toInteger (1 : Matrix (Fin n) (Fin n) F) isIntegralMatrix_one = 1 := by
  refine Matrix.map_injective (f := 𝒪[F].subtype) Subtype.val_injective ?_
  change Matrix.map _ _ = Matrix.map _ _
  rw [toInteger_map, Matrix.map_one] <;> simp

theorem reduce_one : reduce (1 : Matrix (Fin n) (Fin n) F) = 1 := by
  rw [reduce_eq_map _ isIntegralMatrix_one, toInteger_one, Matrix.map_one] <;> simp

theorem reduce_eq_of_small_sub {M N : Matrix (Fin n) (Fin n) F} (h : IsSmallMatrix (M - N))
    (hN : IsIntegralMatrix N) : reduce M = reduce N := by
  ext i j
  have hMN : M i j = N i j + (M - N) i j := by simp
  change resOf (M i j) = resOf (N i j)
  rw [hMN, resOf_add_of_lt_one (hN i j) (h i j)]

theorem coe_det_toInteger {M : Matrix (Fin n) (Fin n) F} (hM : IsIntegralMatrix M) :
    ((toInteger M hM).det : F) = M.det := by
  have h := RingHom.map_det (𝒪[F].subtype) (toInteger M hM)
  rw [RingHom.mapMatrix_apply, toInteger_map] at h
  exact h

theorem det_le_one {M : Matrix (Fin n) (Fin n) F} (hM : IsIntegralMatrix M) : v M.det ≤ 1 := by
  rw [← coe_det_toInteger hM]
  exact (toInteger M hM).det.2

theorem resOf_det {M : Matrix (Fin n) (Fin n) F} (hM : IsIntegralMatrix M) :
    resOf M.det = (reduce M).det := by
  rw [reduce_eq_map _ hM, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    resOf_of_le_one (det_le_one hM)]
  congr 1
  exact Subtype.ext (coe_det_toInteger hM).symm

/-- An integral matrix whose reduction is invertible has a unit determinant. -/
theorem valuation_det_eq_one {M : Matrix (Fin n) (Fin n) F} (hM : IsIntegralMatrix M)
    (hdet : (reduce M).det ≠ 0) : v M.det = 1 :=
  val_eq_one_of_resOf_ne_zero (det_le_one hM) (by rwa [resOf_det hM])

theorem isIntegralMatrix_adjugate {M : Matrix (Fin n) (Fin n) F} (hM : IsIntegralMatrix M) :
    IsIntegralMatrix M.adjugate := by
  have h := RingHom.map_adjugate (𝒪[F].subtype) (toInteger M hM)
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, toInteger_map] at h
  rw [← h]
  intro i j
  exact ((toInteger M hM).adjugate i j).2

/-- An integral matrix whose reduction is invertible has an integral inverse. -/
theorem isIntegralMatrix_inv {M : Matrix (Fin n) (Fin n) F} (hM : IsIntegralMatrix M)
    (hdet : (reduce M).det ≠ 0) : IsIntegralMatrix M⁻¹ := by
  have hv := valuation_det_eq_one hM hdet
  intro i j
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Valuation.map_mul,
    map_inv₀, hv, inv_one, one_mul]
  exact isIntegralMatrix_adjugate hM i j

theorem charpoly_eq_map {M : Matrix (Fin n) (Fin n) F} (hM : IsIntegralMatrix M) :
    M.charpoly = (toInteger M hM).charpoly.map (𝒪[F].subtype) := by
  rw [← Matrix.charpoly_map, toInteger_map]

theorem charpoly_reduce {M : Matrix (Fin n) (Fin n) F} (hM : IsIntegralMatrix M) :
    (reduce M).charpoly = (toInteger M hM).charpoly.map (IsLocalRing.residue 𝒪[F]) := by
  rw [← Matrix.charpoly_map, reduce_eq_map _ hM]

/-- Over a nonarchimedean local field, an integral matrix whose reduction has an irreducible
characteristic polynomial has an irreducible characteristic polynomial. -/
theorem irreducible_charpoly_of_reduce [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {M : Matrix (Fin n) (Fin n) F}
    (hM : IsIntegralMatrix M) (hirr : Irreducible (reduce M).charpoly) :
    Irreducible M.charpoly := by
  have hO : Irreducible (toInteger M hM).charpoly := by
    rw [charpoly_reduce hM] at hirr
    exact Monic.irreducible_of_irreducible_map (IsLocalRing.residue 𝒪[F]) _
      (Matrix.charpoly_monic _) hirr
  have : IsFractionRing 𝒪[F] F := (Valuation.integer.integers v).isFractionRing
  rw [charpoly_eq_map hM]
  exact ((Matrix.charpoly_monic _).irreducible_iff_irreducible_map_fraction_map
    (K := F)).mp hO

end Matrices

end Langlands.IntegralMatrixReduction
