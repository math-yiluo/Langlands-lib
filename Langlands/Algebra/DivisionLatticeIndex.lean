import Langlands.Algebra.DivisionParahoric
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # The shift of the standard lattice chain and the index of a lattice in `D^m` -/

noncomputable section

open Matrix

namespace Langlands.CentralDivision

universe u

variable (K D : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D] (m : ℕ)

variable {K D m}

/-! ### The shift `Π` -/

theorem val_finRotate (a : Fin m) :
    ((finRotate m a : Fin m) : ℕ) = if (a : ℕ) + 1 = m then 0 else (a : ℕ) + 1 := by
  cases m with
  | zero => exact a.elim0
  | succ k =>
    rw [coe_finRotate]
    have : a = Fin.last k ↔ (a : ℕ) + 1 = k + 1 := by
      rw [Fin.ext_iff, Fin.val_last]
      omega
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (this.mp h1) h2
    · exact absurd (this.mpr h2) h1
    · rfl

theorem stdExp_finRotate_of_ne {a : Fin m} (h : (a : ℕ) + 1 ≠ m) (s : ℤ) :
    stdExp m s (finRotate m a) = stdExp m (s + 1) a := by
  rw [stdExp, stdExp, val_finRotate]
  simp only [h, ite_false]
  congr 1
  push_cast
  ring

theorem stdExp_finRotate_of_eq {a : Fin m} (h : (a : ℕ) + 1 = m) (s : ℤ) :
    stdExp m (s + 1) a = stdExp m s (finRotate m a) + 1 := by
  have hm : (m : ℤ) ≠ 0 := by omega
  rw [stdExp, stdExp, val_finRotate]
  simp only [h, ite_true]
  rw [Nat.cast_zero, add_zero, ← Int.add_mul_ediv_right _ _ hm, one_mul]
  congr 1
  have : ((a : ℕ) : ℤ) + 1 = m := by exact_mod_cast h
  omega

variable (K D m) in
/-- The diagonal part of the shift: `ϖ` in the last coordinate and `1` elsewhere. -/
def shiftDiag (a : Fin m) : D := if (a : ℕ) + 1 = m then uniformizer K D else 1

variable (K D m) in
/-- The inverse of `shiftDiag`. -/
def shiftDiagInv (a : Fin m) : D := if (a : ℕ) + 1 = m then (uniformizer K D)⁻¹ else 1

variable (K D m) in
/-- The shift `Π = diag(1, …, 1, ϖ) · P`, where `P` is the permutation matrix of the cyclic
rotation: `(Π v)_a = v_{a+1}` for `a < m - 1` and `(Π v)_{m-1} = ϖ v_0`. -/
def shift : (Matrix (Fin m) (Fin m) D)ˣ where
  val := diagonal (shiftDiag K D m) * Equiv.Perm.permMatrix D (finRotate m)
  inv := Equiv.Perm.permMatrix D (finRotate m)⁻¹ * diagonal (shiftDiagInv K D m)
  val_inv := by
    rw [mul_assoc, ← mul_assoc (Equiv.Perm.permMatrix D (finRotate m)), ← permMatrix_mul, inv_mul_cancel,
      permMatrix_one, one_mul, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    simp only [shiftDiag, shiftDiagInv]
    split_ifs
    · exact mul_inv_cancel₀ (uniformizer_ne_zero K D)
    · exact mul_one 1
  inv_val := by
    rw [mul_assoc, ← mul_assoc (diagonal _), diagonal_mul_diagonal]
    have : (fun a => shiftDiagInv K D m a * shiftDiag K D m a) = fun _ => 1 := by
      funext a
      simp only [shiftDiag, shiftDiagInv]
      split_ifs
      · exact inv_mul_cancel₀ (uniformizer_ne_zero K D)
      · exact mul_one 1
    rw [this, diagonal_one, one_mul, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

theorem shift_mulVec_apply (v : Fin m → D) (a : Fin m) :
    ((shift K D m : Matrix (Fin m) (Fin m) D) *ᵥ v) a = shiftDiag K D m a * v (finRotate m a) := by
  change ((diagonal (shiftDiag K D m) * Equiv.Perm.permMatrix D (finRotate m)) *ᵥ v) a = _
  rw [← mulVec_mulVec, mulVec_diagonal, PEquiv.toMatrix_toPEquiv_mulVec, Function.comp_apply]

/-- `Π v ∈ Λ_{s+1}` if and only if `v ∈ Λ_s`. -/
theorem shift_mulVec_mem_iff (v : Fin m → D) (s : ℤ) :
    (shift K D m : Matrix (Fin m) (Fin m) D) *ᵥ v ∈ stdLattice K D m (s + 1) ↔
      v ∈ stdLattice K D m s := by
  rw [mem_stdLattice, mem_stdLattice]
  have key : ∀ a : Fin m, ((shift K D m : Matrix (Fin m) (Fin m) D) *ᵥ v) a ∈
      lattice K D (stdExp m (s + 1) a) ↔
        v (finRotate m a) ∈ lattice K D (stdExp m s (finRotate m a)) := by
    intro a
    rw [shift_mulVec_apply, shiftDiag]
    split_ifs with h
    · rw [stdExp_finRotate_of_eq h, ← zpow_one (uniformizer K D),
        uniformizer_zpow_mul_mem_lattice_iff]
    · rw [one_mul, stdExp_finRotate_of_ne h]
  simp only [key]
  refine ⟨fun h b => ?_, fun h a => h _⟩
  have := h ((finRotate m).symm b)
  rwa [Equiv.apply_symm_apply] at this

/-- `Π Λ_s = Λ_{s+1}`. -/
theorem latMap_shift_stdLattice (s : ℤ) :
    latMap m ↑(shift K D m) (stdLattice K D m s) = stdLattice K D m (s + 1) := by
  ext u
  rw [mem_latMap]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (shift_mulVec_mem_iff v s).mpr hv
  · intro hu
    refine ⟨↑(shift K D m)⁻¹ *ᵥ u, (shift_mulVec_mem_iff _ s).mp ?_, ?_⟩
    · rwa [mulVec_mulVec, Units.mul_inv, one_mulVec]
    · rw [mulVec_mulVec, Units.mul_inv, one_mulVec]

/-- `Π^k Λ_s = Λ_{s+k}`. -/
theorem latMap_shift_zpow_stdLattice (k s : ℤ) :
    latMap m ↑(shift K D m ^ k) (stdLattice K D m s) = stdLattice K D m (s + k) := by
  induction k using Int.induction_on generalizing s with
  | zero => rw [zpow_zero, Units.val_one, latMap_one, add_zero]
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, latMap_mul, latMap_shift_stdLattice, ih]
    congr 1
    ring
  | pred k ih =>
    have h1 : latMap m ↑(shift K D m)⁻¹ (stdLattice K D m s) = stdLattice K D m (s - 1) := by
      conv_lhs => rw [show s = s - 1 + 1 by ring, ← latMap_shift_stdLattice]
      rw [latMap_inv_latMap]
    rw [zpow_sub_one, Units.val_mul, latMap_mul, h1, ih]
    congr 1
    ring

/-- Conjugation by `Π^k` shifts the parahoric subgroups. -/
theorem mem_parahoricUnits_image_add (k : ℤ) (t : Finset ℤ) (g : (Matrix (Fin m) (Fin m) D)ˣ) :
    g ∈ parahoricUnits K D m (t.image (· + k)) ↔
      shift K D m ^ (-k) * g * shift K D m ^ k ∈ parahoricUnits K D m t := by
  rw [mem_parahoricUnits, mem_parahoricUnits, Finset.forall_mem_image]
  refine forall₂_congr fun s _ => ?_
  rw [Units.val_mul, Units.val_mul, latMap_mul, latMap_mul, latMap_shift_zpow_stdLattice]
  constructor
  · intro h
    rw [h, latMap_shift_zpow_stdLattice]
    congr 1
    ring
  · intro h
    have h2 := congrArg (latMap m ↑(shift K D m ^ k)) h
    rwa [← latMap_mul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
      latMap_one, latMap_shift_zpow_stdLattice] at h2

theorem matDeg_shift (hm : 0 < m) : matDeg K D m (shift K D m) = 1 := by
  have h := matDeg_eq_of_latMap_eq (K := K) hm (g := shift K D m) (h := 1) (s := 1)
    (by rw [Units.val_one, latMap_one, latMap_shift_stdLattice, zero_add])
  rw [h, matDeg_one, zero_add]

/-! ### The index of a lattice -/

variable (K D m) in
/-- The index of a lattice `L = g Λ_0`: the degree of `g`, which does not depend on `g`. It is
`0` for subgroups which are not of the form `g Λ_0`. -/
def latIdx (L : AddSubgroup (Fin m → D)) : ℤ :=
  open Classical in
  if h : ∃ g : (Matrix (Fin m) (Fin m) D)ˣ, latMap m ↑g (stdLattice K D m 0) = L then
    matDeg K D m h.choose
  else 0

/-- For `m > 0`, `idx (g Λ_s) = deg g + s`. -/
theorem latIdx_latMap (hm : 0 < m) (g : (Matrix (Fin m) (Fin m) D)ˣ) (s : ℤ) :
    latIdx K D m (latMap m ↑g (stdLattice K D m s)) = matDeg K D m g + s := by
  have h : ∃ g' : (Matrix (Fin m) (Fin m) D)ˣ,
      latMap m ↑g' (stdLattice K D m 0) = latMap m ↑g (stdLattice K D m s) :=
    ⟨g * stdDiag K D m s, by rw [Units.val_mul, latMap_mul, latMap_stdDiag]⟩
  rw [latIdx]
  split_ifs
  exact matDeg_eq_of_latMap_eq hm h.choose_spec

theorem latIdx_rmulLat (hm : 0 < m) {L : AddSubgroup (Fin m → D)} (hL : IsLattice K D m L) :
    latIdx K D m (rmulLat m L (uniformizer K D)) = latIdx K D m L + m := by
  obtain ⟨g, rfl⟩ := exists_eq_latMap_stdLattice_zero hL
  rw [← latMap_rmulLat, ← zpow_one (uniformizer K D), rmulLat_stdLattice, zero_add, mul_one,
    latIdx_latMap hm, latIdx_latMap hm, add_zero]

/-- For `m > 0`, a right integral subgroup `L'` between `L ϖ` and a lattice `L` is `g Λ_s` for some
`0 ≤ s ≤ m`, where `g Λ_0 = L`; its index is `idx L + s`, and `s = 0` only for `L' = L`, `s = m`
only for `L' = L ϖ`. -/
theorem exists_latIdx_of_between (hm : 0 < m) {L L' : AddSubgroup (Fin m → D)}
    (hL : IsLattice K D m L) (hL' : IsRightIntegral K D m L')
    (h1 : rmulLat m L (uniformizer K D) ≤ L') (h2 : L' ≤ L) :
    ∃ s : ℕ, s ≤ m ∧ latIdx K D m L' = latIdx K D m L + s ∧ (s = 0 → L' = L) ∧
      (s = m → L' = rmulLat m L (uniformizer K D)) := by
  classical
  obtain ⟨g, hg, hs⟩ := exists_latMap_stdLattice_of_isChain hL {L'}
    (by simpa using ⟨hL', h1, h2⟩) (by simp)
  obtain ⟨s, hsm, hL's⟩ := hs L' (Finset.mem_singleton_self _)
  refine ⟨s, hsm, ?_, fun h0 => ?_, fun hmm => ?_⟩
  · rw [hL's, ← hg, latIdx_latMap hm, latIdx_latMap hm, add_zero]
  · rw [hL's, h0, Nat.cast_zero, hg]
  · rw [hL's, hmm, ← hg, ← latMap_rmulLat, ← zpow_one (uniformizer K D), rmulLat_stdLattice,
      zero_add, mul_one]

end Langlands.CentralDivision
