import Langlands.Group.GL.PositiveIntertwiningSpherical

/-! # Reduction of composition to length additivity and adjacent inverses -/

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear

private theorem exists_adjacent_descent {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : w ≠ 1) :
    ∃ k k' : Fin n, k.val + 1 = k'.val ∧ w k' < w k := by
  cases n with
  | zero => exact (hw (Equiv.ext fun i => Fin.elim0 i)).elim
  | succ n => exact PositiveSpherical.exists_descent hw

private theorem inversionCount_simpleReflection_mul_step {n : ℕ}
    (w : Equiv.Perm (Fin n)) {k k' : Fin n} (hk : k.val + 1 = k'.val) :
    let L := permutationInversionCount n
    let r := simpleReflection k k'
    L (r * w) = L w + 1 ∨ L w = L (r * w) + 1 := by
  let r := simpleReflection k k'
  let L := permutationInversionCount n
  change L (r * w) = L w + 1 ∨ L w = L (r * w) + 1
  have hrInv : r⁻¹ = r := by simp [r, simpleReflection]
  have hrSq : r * r = 1 := Equiv.swap_mul_self _ _
  have hlen : L (r * w) = L (w⁻¹ * r) := by
    unfold L
    rw [← permutationInversionCount_inv (r * w), mul_inv_rev, hrInv]
  have hwInv : L w⁻¹ = L w := permutationInversionCount_inv w
  by_cases h : w⁻¹ k' < w⁻¹ k
  · right
    rw [hlen, ← hwInv]
    exact (permutationInversionCount_mul_simpleReflection hk h).symm
  · have hkk : k ≠ k' := by
      intro e
      rw [e] at hk
      omega
    have hlt : w⁻¹ k < w⁻¹ k' := lt_of_le_of_ne (le_of_not_gt h) fun e =>
      hkk ((w⁻¹ : Equiv.Perm (Fin n)).injective e)
    have hd : (w⁻¹ * r) k' < (w⁻¹ * r) k := by
      simpa only [r, simpleReflection, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right] using hlt
    have hstep : L (w⁻¹ * r * r) + 1 = L (w⁻¹ * r) :=
      permutationInversionCount_mul_simpleReflection hk hd
    rw [mul_assoc, hrSq, mul_one, hwInv] at hstep
    exact Or.inl (hlen.trans hstep.symm)

/-- For linear maps between spaces indexed by permutations, length-additive
composition and adjacent inverse identities imply unrestricted composition. -/
theorem linearMap_comp_of_length_additive_of_adjacent_inverse {n : ℕ}
    (V : Equiv.Perm (Fin n) → Type*) [∀ u, AddCommMonoid (V u)] [∀ u, Module ℂ (V u)]
    (T : ∀ u v, V u →ₗ[ℂ] V v)
    (hadd : ∀ u v w,
      permutationInversionCount n (w * u⁻¹) =
        permutationInversionCount n (w * v⁻¹) + permutationInversionCount n (v * u⁻¹) →
      (T v w).comp (T u v) = T u w)
    (hinv : ∀ u (k k' : Fin n), k.val + 1 = k'.val →
      (T (simpleReflection k k' * u) u).comp (T u (simpleReflection k k' * u)) = LinearMap.id) :
    ∀ u v w, (T v w).comp (T u v) = T u w := by
  let L := permutationInversionCount n
  suffices ∀ m : ℕ, ∀ v w, L (w * v⁻¹) = m → ∀ u,
      (T v w).comp (T u v) = T u w from
    fun u v w => this _ v w rfl u
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro v w hm u
    by_cases hwv : w = v
    · subst w
      apply hadd
      simp [permutationInversionCount_one]
    have hrel : w * v⁻¹ ≠ 1 := by
      intro e
      apply hwv
      calc w = (w * v⁻¹) * v := by simp
           _ = v := by simp [e]
    obtain ⟨k, k', hk, hdesc⟩ := exists_adjacent_descent hrel
    let r := simpleReflection k k'
    let d := r * v
    have hrInv : r⁻¹ = r := by simp [r, simpleReflection]
    have hrSq : r * r = 1 := Equiv.swap_mul_self _ _
    have hrLen : L r = 1 := permutationInversionCount_simpleReflection hk
    have hwd : w * d⁻¹ = (w * v⁻¹) * r := by
      simp [d, mul_inv_rev, hrInv, mul_assoc]
    have hdv : d * v⁻¹ = r := by simp [d, mul_assoc]
    have hvd : v * d⁻¹ = r := by simp [d, mul_inv_rev, hrInv]
    have hstep : L (w * d⁻¹) + 1 = L (w * v⁻¹) := by
      rw [hwd]
      exact permutationInversionCount_mul_simpleReflection hk hdesc
    have hwComp := hadd v d w (by
      change L (w * v⁻¹) = L (w * d⁻¹) + L (d * v⁻¹)
      rw [hdv, hrLen, hstep])
    have hrec : (T d w).comp (T u d) = T u w :=
      ih (L (w * d⁻¹)) (by omega) d w rfl u
    rw [← hwComp, LinearMap.comp_assoc, ← hrec]
    congr 1
    have hdu : d * u⁻¹ = r * (v * u⁻¹) := mul_assoc _ _ _
    rcases inversionCount_simpleReflection_mul_step (v * u⁻¹) hk with hUp | hDown
    · apply hadd
      change L (d * u⁻¹) = L (d * v⁻¹) + L (v * u⁻¹)
      rw [hdu, hdv, hrLen, Nat.add_comm]
      exact hUp
    · have hComp := hadd u d v (by
        change L (v * u⁻¹) = L (v * d⁻¹) + L (d * u⁻¹)
        rw [hdu, hvd, hrLen, Nat.add_comm]
        exact hDown)
      have hInv := hinv d k k' hk
      have hrd : r * d = v := by rw [show d = r * v from rfl, ← mul_assoc, hrSq, one_mul]
      change (T (r * d) d).comp (T d (r * d)) = LinearMap.id at hInv
      rw [hrd] at hInv
      rw [← hComp, ← LinearMap.comp_assoc, hInv, LinearMap.id_comp]

end Langlands.NormalizedIntertwining.Archimedean
