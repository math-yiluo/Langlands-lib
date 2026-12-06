import Langlands.Algebra.RankOneMatrixCasimir
import Langlands.Algebra.RankOneMatrixRootBasis
import Mathlib.Tactic.NoncommRing

/-! # The trace Casimir ordered along the rank-one parabolic -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Algebra.RankOneMatrix

open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {a b : Fin n}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => UniversalEnvelopingAlgebra ℂ Mat
local notation "j" => (ι ℂ)

private abbrev E (i k : Fin n) : Mat := Matrix.single i k 1

private abbrev middleFinset (a b : Fin n) : Finset (Fin n) := (Finset.univ.erase a).erase b

private theorem mem_middleFinset (i : Fin n) : i ∈ middleFinset a b ↔ i ≠ a ∧ i ≠ b := by
  simp [middleFinset, and_comm]

/-- The diagonal and middle-block Casimir terms in the Levi apart from the split direction. -/
def leviTraceSquare (a b : Fin n) : U :=
  (1 / 2 : ℂ) • (j (E a a + E b b)) ^ 2 +
    ∑ i : Middle a b, ∑ k : Middle a b, j (E i k) * j (E k i)

/-- The mixed terms of the trace Casimir with every positive factor placed first. -/
def positiveTraceSquare (hab : a ≠ b) : U :=
  (2 : ℕ) • (j (centralRoot hab : Mat) * j (E b a) +
    ∑ i : Middle a b, (j (upperRoot i : Mat) * j (E i a) +
      j (lowerRoot hab i : Mat) * j (E b i)))

/-- The rank-one parabolic formula for the trace Casimir, with split term
`H²/2 - (#Middle + 1) H`. -/
def RankOneMatrixCasimirProjectionStatement (hab : a ≠ b) : Prop :=
  traceSquare n =
    (1 / 2 : ℂ) • (j (splitElement a b)) ^ 2 -
      (Fintype.card (Middle a b) + 1) • j (splitElement a b) +
    leviTraceSquare a b + positiveTraceSquare hab

/-- The number of middle coordinates plus one is one less than the matrix size. -/
theorem card_middle_add_one (hab : a ≠ b) :
    Fintype.card (Middle a b) + 1 = n - 1 := by
  rw [Fintype.card_of_subtype (middleFinset a b) mem_middleFinset]
  have hb : b ∈ (Finset.univ : Finset (Fin n)).erase a := by simp [hab.symm]
  change ((Finset.univ.erase a).erase b).card + 1 = _
  rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin]
  have hcard := Finset.card_pos.mpr ⟨b, hb⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin] at hcard
  omega

private theorem sum_middle_add {A : Type*} [AddCommMonoid A] (hab : a ≠ b) (f : Fin n → A) :
    (∑ i, f i) = f a + f b + ∑ i : Middle a b, f i := by
  have hb : b ∈ (Finset.univ : Finset (Fin n)).erase a := by simp [hab.symm]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), ← Finset.sum_erase_add _ _ hb]
  change (∑ i ∈ middleFinset a b, f i) + f b + f a = _
  rw [Finset.sum_subtype (middleFinset a b) mem_middleFinset f]
  ac_rfl

private theorem split_image (hab : a ≠ b) :
    (j (splitElement a b) : U) = j (E a a) - j (E b b) := by
  rw [← map_sub]
  apply congrArg (fun X : Mat => (j X : U))
  change Matrix.diagonal _ = Matrix.single a a (1 : ℂ) - Matrix.single b b 1
  rw [← Matrix.diagonal_single a, ← Matrix.diagonal_single b, Matrix.diagonal_sub]
  apply congrArg Matrix.diagonal
  funext i
  by_cases ha : i = a
  · subst i
    simp [hab]
  · by_cases hb : i = b
    · subst i
      simp [weight, hab.symm]
    · simp [weight, ha, hb]

private theorem opposite_products (i k : Fin n) :
    (j (E i k) : U) * j (E k i) + j (E k i) * j (E i k) =
      (2 : ℕ) • (j (E i k) * j (E k i)) - (j (E i i) - j (E k k)) := by
  have h : (j (E i k) : U) * j (E k i) - j (E k i) * j (E i k) =
      j (E i i) - j (E k k) := by
    change ⁅j (E i k), j (E k i)⁆ = _
    rw [← LieHom.map_lie, Ring.lie_def, map_sub]
    simp
  rw [two_nsmul, ← h]
  abel

private theorem diagonal_squares (X Y : U) :
    X ^ 2 + Y ^ 2 = (1 / 2 : ℂ) • (X - Y) ^ 2 + (1 / 2 : ℂ) • (X + Y) ^ 2 := by
  rw [← smul_add]
  have h : (X - Y) ^ 2 + (X + Y) ^ 2 = (2 : ℂ) • (X ^ 2 + Y ^ 2) := by
    rw [two_smul]
    noncomm_ring
  rw [h, smul_smul]
  norm_num

/-- Move the positive factors to the left, collecting the commutators in the split term. -/
theorem rankOneMatrixCasimirProjection (hab : a ≠ b) :
    RankOneMatrixCasimirProjectionStatement hab := by
  let F (i k : Fin n) : U := j (E i k) * j (E k i)
  let H : U := j (splitElement a b)
  have hmiddle (i : Middle a b) :
      F a i + F i a + (F i b + F b i) = (2 : ℕ) • (F a i + F i b) - H := by
    dsimp only [F, H]
    rw [opposite_products a i, opposite_products i b, split_image hab]
    simp only [two_nsmul]
    abel
  unfold RankOneMatrixCasimirProjectionStatement
  calc
    traceSquare n = (F a a + F b b) + (F a b + F b a) +
        (∑ i : Middle a b, (F a i + F i a + (F i b + F b i))) +
        (∑ i : Middle a b, ∑ k : Middle a b, F i k) := by
      rw [traceSquare_eq_sum]
      change (∑ i, ∑ k, F i k) = _
      rw [sum_middle_add hab (fun i => ∑ k, F i k),
        sum_middle_add hab (F a), sum_middle_add hab (F b)]
      have hrows : (∑ i : Middle a b, ∑ k, F i k) =
          ∑ i : Middle a b, (F i a + F i b + ∑ k : Middle a b, F i k) :=
        Finset.sum_congr rfl fun i _ => sum_middle_add hab (F i)
      simp only [hrows, Finset.sum_add_distrib]
      ac_rfl
    _ = _ := by
      have habPair : F a b + F b a = (2 : ℕ) • F a b - H := by
        simpa only [F, H, split_image hab] using opposite_products a b
      have hdiags : F a a + F b b =
          (1 / 2 : ℂ) • H ^ 2 + (1 / 2 : ℂ) • (j (E a a + E b b)) ^ 2 := by
        simpa only [F, H, split_image hab, map_add, pow_two] using
          diagonal_squares (j (E a a)) (j (E b b))
      rw [hdiags, habPair]
      simp_rw [hmiddle]
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_const, Finset.card_univ]
      change _ = (1 / 2 : ℂ) • H ^ 2 - (Fintype.card (Middle a b) + 1) • H +
        ((1 / 2 : ℂ) • (j (E a a + E b b)) ^ 2 + ∑ i : Middle a b, ∑ k : Middle a b, F i k) +
          (2 : ℕ) • (F a b + ∑ i : Middle a b, (F a i + F i b))
      simp only [smul_add, add_nsmul, one_nsmul]
      abel

end Langlands.Algebra.RankOneMatrix
