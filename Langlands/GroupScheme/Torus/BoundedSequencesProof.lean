import Langlands.GroupScheme.Torus.BoundedSequences

/-! # Division of orders up to a bounded remainder -/

universe u

namespace Langlands.GroupScheme.CharacterAction

variable {L : Type u} [Field L] (O : ValuationSubring L)

private theorem divideOrder [IsDiscreteValuationRing O] {π : O} (hπ : Irreducible π)
    {n : ℕ} (hn : 0 < n) {x : L} (hx : x ≠ 0) :
    ∃ y : L, y ≠ 0 ∧ O.valuation (y ^ n * x⁻¹) ≤ (O.valuation π ^ n)⁻¹ ∧
      O.valuation (x * (y ^ n)⁻¹) ≤ 1 := by
  obtain ⟨k, u, hu⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ hx
  rw [Units.smul_def, Algebra.smul_def] at hu
  change x = ((u : O) : L) * (π : L) ^ k at hu
  have hp : (π : L) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  let y := (π : L) ^ (k / (n : ℤ))
  let r := (k % (n : ℤ)).toNat
  have hn' : 0 < (n : ℤ) := by omega
  have hr : (r : ℤ) = k % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne')
  have hrn : r ≤ n := by have := Int.emod_lt_of_pos k hn'; omega
  have hy : y ≠ 0 := zpow_ne_zero _ hp
  have hv : O.valuation (x * (y ^ n)⁻¹) = O.valuation π ^ r := by
    have he : x = ((u : O) : L) * (π : L) ^ r * y ^ n := by
      rw [hu, mul_assoc, ← zpow_natCast (π : L), ← zpow_natCast y]
      dsimp only [y]
      rw [← zpow_mul, ← zpow_add₀ hp, hr, mul_comm (k / (n : ℤ)), Int.emod_add_mul_ediv]
    rw [he, mul_inv_cancel_right₀ (pow_ne_zero _ hy), map_mul,
      (O.valuation_eq_one_iff _).mp u.isUnit, one_mul, map_pow]
  refine ⟨y, hy, ?_, hv.le.trans (pow_le_one₀ zero_le (O.valuation_le_one π))⟩
  have hpos : 0 < O.valuation π := O.valuation.pos_iff.mpr hp
  rw [show y ^ n * x⁻¹ = (x * (y ^ n)⁻¹)⁻¹ by rw [mul_inv_rev, inv_inv], map_inv₀, hv]
  exact (inv_le_inv₀ (pow_pos hpos _) (pow_pos hpos _)).mpr
    (pow_le_pow_of_le_one hpos.le (O.valuation_le_one π) hrn)

/-- The elementary boundedness and divisibility properties of valued sequences. -/
theorem boundedSequences_properties : BoundedSequencesStatement.{u} := by
  intro L _ O
  refine ⟨fun z h => ⟨1, fun i => (O.valuation_le_one_iff _).mpr (h i)⟩, ?_⟩
  intro n hn
  constructor
  · rintro z ⟨b, hb⟩
    refine ⟨max 1 b, fun i => ?_⟩
    have hi := hb i
    rw [Pi.pow_apply, map_pow] at hi
    rcases le_total (O.valuation (z i)) 1 with h|h
    · exact h.trans (le_max_left ..)
    · exact ((le_self_pow₀ h hn.ne').trans hi).trans (le_max_right ..)
  · intro _ x
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    have hx : ∀ i, (x : ℕ → L) i ≠ 0 := fun i =>
      (x.isUnit.map (Pi.evalMonoidHom (fun _ : ℕ => L) i)).ne_zero
    choose y hy h using fun i => divideOrder O hπ hn (hx i)
    let Y : (ℕ → L)ˣ := ⟨y, y⁻¹, funext fun i => mul_inv_cancel₀ (hy i),
      funext fun i => inv_mul_cancel₀ (hy i)⟩
    refine ⟨Y, ⟨(O.valuation π ^ n)⁻¹, fun i => ?_⟩, ⟨1, fun i => ?_⟩⟩
    · rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Pi.mul_apply,
        Pi.pow_apply, Pi.inv_apply]
      exact (h i).1
    · rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Pi.mul_apply,
        Pi.inv_apply, Pi.pow_apply]
      exact (h i).2

end Langlands.GroupScheme.CharacterAction
