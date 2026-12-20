import Langlands.Ngo.Counting.TorusKernel
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Lang surjectivity and fixed points of a one-dimensional torus -/

namespace Langlands.Ngo.Counting

private lemma unit_pow_surjective {L : Type*} [Field L] [IsAlgClosed L]
    {n : ℕ} (hn : 0 < n) : Function.Surjective fun t : Lˣ => t ^ n := by
  intro r
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (r : L) hn
  have h : z ≠ 0 := fun e => r.ne_zero (by rw [← hz, e, zero_pow hn.ne'])
  exact ⟨Units.mk0 z h, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz)⟩

/-- Compute the Lang map and count fixed points in either torus coordinate. -/
theorem torusKernel : TorusKernelStatement := by
  intro k _ _ P _ B _ c σ split D
  let N := if split then Nat.card k - 1 else Nat.card k + 1
  have hq : 0 < Nat.card k := Nat.card_pos
  have hq0 : (Nat.card k : k) = 0 := by
    let := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card, Nat.cast_card_eq_zero]
  have : NeZero (N : k) := by
    constructor
    unfold N
    split <;> simp [Nat.cast_sub hq, hq0]
  have : NeZero N := .of_neZero_natCast k
  let a := fun t : (AlgebraicClosure k)ˣ => D.incl (t ^ Nat.card k)
  have ker (t) : c (a t) = 1 := by
    rw [← MonoidHom.mem_ker, ← D.range_eq]
    exact ⟨_, rfl⟩
  have lang (t) : a t * (σ (a t))⁻¹ = D.incl (t ^ N) := by
    dsimp only [a, N]
    rw [D.frobenius, ← map_inv, ← map_mul]
    congr 1
    split
    · rw [mul_inv_eq_iff_eq_mul, ← pow_succ, Nat.sub_add_cancel hq]
    · rw [inv_inv, pow_succ]
  constructor
  · intro p hp
    rw [← MonoidHom.mem_ker, ← D.range_eq] at hp
    obtain ⟨r, rfl⟩ := hp
    obtain ⟨t, ht⟩ := unit_pow_surjective (NeZero.pos N) r
    exact ⟨a t, ker t, (lang t).trans (congrArg D.incl ht)⟩
  have fixed (t) : σ (a t) = a t ↔ t ∈ rootsOfUnity N (AlgebraicClosure k) := by
    rw [eq_comm, ← mul_inv_eq_one, lang, ← map_one D.incl, D.injective.eq_iff,
      mem_rootsOfUnity]
  let f : rootsOfUnity N (AlgebraicClosure k) → FixedKernel c σ := fun t =>
    ⟨a t, ker t, (fixed t).mpr t.property⟩
  have inj : Function.Injective f := by
    intro t u h
    have he : σ (a t) = σ (a u) := congrArg σ (congrArg Subtype.val h)
    dsimp only [a] at he
    rw [D.frobenius, D.frobenius, D.injective.eq_iff] at he
    apply Subtype.ext
    split at he <;> simpa using he
  have surj : Function.Surjective f := by
    rintro ⟨p, hp, hσ⟩
    rw [← MonoidHom.mem_ker, ← D.range_eq] at hp
    obtain ⟨r, rfl⟩ := hp
    obtain ⟨t, rfl⟩ := unit_pow_surjective hq r
    exact ⟨⟨t, (fixed t).mp hσ⟩, rfl⟩
  refine ⟨Finite.of_surjective f surj, ?_⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj, surj⟩).symm).trans
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity (AlgebraicClosure k) N)

end Langlands.Ngo.Counting
