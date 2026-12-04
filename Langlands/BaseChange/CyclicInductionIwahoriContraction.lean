import Langlands.Representation.Conductor.PrincipalCongruenceBasisProof
import Langlands.Representation.Unramified.HeckeOperators
import Mathlib.Algebra.CharP.Lemmas

/-! # Prime powers in the positive Iwahori subgroup -/

noncomputable section

namespace Langlands.BaseChange

open Filter Matrix Langlands.Conductor Langlands.Unramified
open scoped Topology

universe u

private theorem matrix_power_apply_eq_zero_of_gap {R : Type*} [Semiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (hA : ∀ i j : Fin n, j ≤ i → A i j = 0) :
    ∀ (k : ℕ) (i j : Fin n), j.val < i.val + k → (A ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j h
    rw [pow_zero, Matrix.one_apply_ne]
    exact fun hij => by subst j; omega
  | succ k ih =>
    intro i j h
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : l.val < i.val + k
    · rw [ih i l hl, zero_mul]
    · have h' : j ≤ l := Fin.le_iff_val_le_val.mpr (by omega)
      rw [hA l j h', mul_zero]

private theorem one_add_pow_of_mul_eq_zero {A : Type*} [Ring A] {x : A} (hx : x * x = 0)
    (n : ℕ) : (1 + x) ^ n = 1 + n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hzero : (n • x) * x = 0 := by rw [nsmul_eq_mul, mul_assoc, hx, mul_zero]
    rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, hzero, add_zero, succ_nsmul]
    abel

private theorem integralPrincipalCongruence_pow_succ {R : Type*} [CommRing R] {r : ℕ}
    (I : Ideal R) (p : ℕ) (hp : (p : R) ∈ I) (k : ℕ) (hk : 0 < k)
    (g : GeneralLinear (r + 1) R) (hg : g ∈ integralPrincipalCongruence r (I ^ k)) :
    g ^ p ∈ integralPrincipalCongruence r (I ^ (k + 1)) := by
  let q := Ideal.Quotient.mk (I ^ (k + 1))
  let f : Matrix (Fin (r + 1)) (Fin (r + 1)) R →+*
      Matrix (Fin (r + 1)) (Fin (r + 1)) (R ⧸ (I ^ (k + 1))) := q.mapMatrix
  let X := g.val - 1
  let Y := f X
  have hX (i j : Fin (r + 1)) : X i j ∈ I ^ k :=
    (mem_integralPrincipalCongruence r (I ^ k) g).mp hg i j
  have hXY (i j : Fin (r + 1)) : (X * X) i j ∈ I ^ (k + 1) := by
    rw [Matrix.mul_apply]
    apply Ideal.sum_mem
    intro l _
    apply Ideal.pow_le_pow_right (I := I) (show k + 1 ≤ k + k by omega)
    rw [pow_add]
    exact Ideal.mul_mem_mul (hX i l) (hX l j)
  have hY : Y * Y = 0 := by
    change f X * f X = 0
    rw [← map_mul]
    ext i j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hXY i j)
  have hpY : p • Y = 0 := by
    ext i j
    change (p • Y) i j = 0
    rw [Matrix.smul_apply]
    change p • q (X i j) = 0
    rw [← map_nsmul q]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [nsmul_eq_mul, pow_succ]
    exact Ideal.mul_mem_mul_rev (hX i j) hp
  have hgY : f g.val = 1 + Y := by
    change f g.val = 1 + f (g.val - 1)
    rw [map_sub, map_one]
    abel
  have hpow : f (g ^ p).val = 1 := by
    change f (g.val ^ p) = 1
    rw [map_pow, hgY, one_add_pow_of_mul_eq_zero hY, hpY, add_zero]
  apply (mem_integralPrincipalCongruence r (I ^ (k + 1)) (g ^ p)).mpr
  intro i j
  have hzero : f ((g ^ p).val - 1) = 0 := by rw [map_sub, hpow, map_one, sub_self]
  exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg (fun M => M i j) hzero)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {r : ℕ}

local notation "T" => F.canonicalTopologicalData
local notation "O" => F.canonicalTopologicalData.Integers
local notation "I" => IsLocalRing.maximalIdeal O

set_option maxHeartbeats 1900000 in
/-- The `p`-power iterates of an integral matrix with upper unipotent reduction
converge to one in the ambient field group. -/
theorem tendsto_prime_powers_of_upper_unipotent_reduction
    (g : GeneralLinear (r + 1) O)
    (hLower : ∀ i j : Fin (r + 1), j < i → g.val i j ∈ I)
    (hDiagonal : ∀ i, g.val i i - 1 ∈ I) :
    Tendsto (fun s : ℕ => Matrix.GeneralLinearGroup.map (T).Integers.subtype g ^ (p ^ s))
      atTop (𝓝 1) := by
  let : CharP (T).ResidueField p := (T).residueCharP
  let f : Matrix (Fin (r + 1)) (Fin (r + 1)) O →+*
      Matrix (Fin (r + 1)) (Fin (r + 1)) (T).ResidueField := (T).residue.mapMatrix
  let A := f g.val - 1
  have hA (i j : Fin (r + 1)) (hji : j ≤ i) : A i j = 0 := by
    rcases lt_or_eq_of_le hji with hij | rfl
    · change (T).residue (g.val i j) - (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (T).ResidueField) i j = 0
      rw [Matrix.one_apply_ne hij.ne', sub_zero]
      exact (IsLocalRing.residue_eq_zero_iff _).mpr (hLower i j hij)
    · change (T).residue (g.val j j) - (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (T).ResidueField) j j = 0
      rw [Matrix.one_apply_eq, ← map_one (T).residue, ← map_sub]
      exact (IsLocalRing.residue_eq_zero_iff _).mpr (hDiagonal j)
  have hNil : A ^ (r + 1) = 0 := by
    ext i j
    exact matrix_power_apply_eq_zero_of_gap A hA _ i j (by have := j.isLt; omega)
  let : CharP (Matrix (Fin (r + 1)) (Fin (r + 1)) (T).ResidueField) p :=
    charP_of_injective_algebraMap (algebraMap (T).ResidueField
      (Matrix (Fin (r + 1)) (Fin (r + 1)) (T).ResidueField)).injective p
  have hPow₀ : A ^ (p ^ (r + 1)) = 0 :=
    pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le hNil
  have hFirst : g ^ (p ^ (r + 1)) ∈ integralPrincipalCongruence r I := by
    rw [mem_integralPrincipalCongruence]
    intro i j
    apply (IsLocalRing.residue_eq_zero_iff _).mp
    have he : f ((g ^ (p ^ (r + 1))).val - 1) = 0 := by
      change f (g.val ^ (p ^ (r + 1)) - 1) = 0
      rw [map_sub, map_pow, map_one]
      simpa only [A, sub_pow_char_pow_of_commute p (r + 1) (Commute.one_right (f g.val)), one_pow]
        using hPow₀
    exact congrArg (fun M => M i j) he
  have hp : (p : O) ∈ I := by
    apply (IsLocalRing.residue_eq_zero_iff _).mp
    rw [map_natCast, CharP.cast_eq_zero]
  have hLevels (k : ℕ) : g ^ (p ^ (r + 1 + k)) ∈ integralPrincipalCongruence r (I ^ (k + 1)) := by
    induction k with
    | zero => simpa only [add_zero, zero_add, pow_one] using hFirst
    | succ k ih =>
      rw [show r + 1 + (k + 1) = (r + 1 + k) + 1 by omega, pow_succ p, pow_mul]
      exact integralPrincipalCongruence_pow_succ I p hp (k + 1) (Nat.succ_pos _) _ ih
  rw [tendsto_def]
  intro U hU
  obtain ⟨k, _, hK⟩ := principalLevelCofinal F.Carrier r U hU
  filter_upwards [eventually_ge_atTop (r + 1 + k)] with s hs
  let j := s - (r + 1)
  have hs' : s = r + 1 + j := by dsimp only [j]; omega
  apply hK
  change (Matrix.GeneralLinearGroup.map (T).Integers.subtype g) ^ (p ^ s) ∈ principalLevelSubgroup F.Carrier r k
  rw [hs', ← map_pow]
  exact principalLevelSubgroup_antitone F.Carrier r (show k ≤ j + 1 by omega)
    ((map_mem_principalCongruenceSubgroup O r _ _).mpr (hLevels j))

/-- Positive Iwahori matrix points are topologically unipotent in residue characteristic `p`. -/
def CyclicInductionIwahoriContractionStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (r : ℕ)
    (g : GeneralLinear (r + 1) F.canonicalTopologicalData.Integers),
    (∀ i j : Fin (r + 1), j < i → g.val i j ∈
      IsLocalRing.maximalIdeal F.canonicalTopologicalData.Integers) →
    (∀ i, g.val i i - 1 ∈ IsLocalRing.maximalIdeal F.canonicalTopologicalData.Integers) →
    Tendsto (fun s : ℕ => Matrix.GeneralLinearGroup.map
      F.canonicalTopologicalData.Integers.subtype g ^ (p ^ s)) atTop (𝓝 1)

theorem cyclicInductionIwahoriContraction : CyclicInductionIwahoriContractionStatement.{u} := by
  intro p _ F r g hLower hDiagonal
  exact tendsto_prime_powers_of_upper_unipotent_reduction F g hLower hDiagonal

end Langlands.BaseChange
