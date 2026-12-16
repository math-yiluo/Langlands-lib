import Langlands.LocalField.TameLaurent

/-! # Rotations of a tame Laurent parameter -/

noncomputable section

open Module PowerSeries

namespace Langlands.LocalField.TameLaurent

universe u v

section

variable {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]

local notation "R" => PowerSeries K
local notation "F" => LaurentSeries K
local notation "d" => finrank (LaurentSeries K) L

private def rotation (ζ : K) (hζ : ζ ≠ 0) : R ≃+* R where
  __ := rescale ζ
  invFun := rescale ζ⁻¹
  left_inv f := by simp [rescale_rescale, hζ]
  right_inv f := by simp [rescale_rescale, hζ]

private lemma rotation_fixes_expand (ζ : K) {e : ℕ} (he : e ≠ 0)
    (hζ : IsPrimitiveRoot ζ e) (a : R) :
    rotation ζ (hζ.ne_zero he) (expand e he a) = expand e he a := by
  change rescale ζ _ = _
  ext n
  rw [coeff_rescale]
  by_cases hn : e ∣ n
  · rw [(hζ.pow_eq_one_iff_dvd n).mpr hn, one_mul]
  · rw [coeff_expand_of_not_dvd e he a hn, mul_zero]

private lemma exists_rotation (c : Coordinates K L) (ζ : K) (hζ : IsPrimitiveRoot ζ d) :
    ∃ σ : L ≃ₐ[F] L, ∀ (x : L) (a : R), c.fieldEquiv x = algebraMap R F a →
      c.fieldEquiv (σ x) = algebraMap R F (rescale ζ a) := by
  let r := rotation ζ (hζ.ne_zero Module.finrank_pos.ne')
  let ρ : F ≃+* F := IsFractionRing.ringEquivOfRingEquiv r
  let s := (c.fieldEquiv.trans ρ).trans c.fieldEquiv.symm
  have hs (x : L) : c.fieldEquiv (s x) = ρ (c.fieldEquiv x) :=
    c.fieldEquiv.apply_symm_apply _
  have hρ (a : R) : ρ (algebraMap R F a) = algebraMap R F (r a) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap r a
  have hR (a : R) : s (algebraMap R L a) = algebraMap R L a := by
    apply c.fieldEquiv.injective
    rw [hs, c.base_map, hρ, rotation_fixes_expand ζ _ hζ]
  have hF (a : F) : s (algebraMap F L a) = algebraMap F L a := by
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective R a
    simp only [map_div₀, ← IsScalarTower.algebraMap_apply R F L, hR]
  refine ⟨{ s with commutes' := hF }, fun x a hx => ?_⟩
  change c.fieldEquiv (s x) = _
  rw [hs, hx]
  exact hρ a

private lemma rotation_order (c : Coordinates K L) (ζ : K) (hζ : IsPrimitiveRoot ζ d)
    (σ : L ≃ₐ[F] L) (hu : σ c.u = algebraMap R L (C ζ) * c.u) : d ≤ orderOf σ := by
  have hpow (i : ℕ) : (σ ^ i) c.u = algebraMap R L (C (ζ ^ i)) * c.u := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hfix : σ (algebraMap R L (C (ζ ^ i))) = algebraMap R L (C (ζ ^ i)) :=
        (σ.restrictScalars R).commutes _
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, hfix, hu, ← mul_assoc,
        pow_succ, map_mul, map_mul]
  have h := hpow (orderOf σ)
  rw [pow_orderOf_eq_one, AlgEquiv.one_apply] at h
  have hn : c.u ≠ 0 := by
    intro hz
    have hx := c.map_u
    rw [hz, map_zero, ← map_zero (algebraMap R F)] at hx
    exact X_ne_zero (IsFractionRing.injective R F hx.symm)
  apply Nat.le_of_dvd (orderOf_pos σ)
  apply hζ.dvd_of_pow_eq_one
  apply PowerSeries.C_injective
  apply IsFractionRing.injective R F
  apply (algebraMap F L).injective
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, map_one, map_one]
  exact mul_right_cancel₀ hn (h.symm.trans (one_mul c.u).symm)

end

/-- The primitive root rotates the parameter and acts diagonally on integral coefficients. -/
theorem generator {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    (c : Coordinates K L) (ζ : K) (hζ : IsPrimitiveRoot ζ (finrank (LaurentSeries K) L)) :
    GeneratorStatement c ζ hζ := by
  obtain ⟨σ, hσ⟩ := exists_rotation c ζ hζ
  have hu : σ c.u = algebraMap (PowerSeries K) L (C ζ) * c.u := by
    apply c.fieldEquiv.injective
    rw [hσ _ _ c.map_u, rescale_X, map_mul, map_mul, c.base_map, expand_C, c.map_u]
  have hlow := rotation_order c ζ hζ σ hu
  have hhigh : Nat.card (L ≃ₐ[LaurentSeries K] L) ≤ finrank (LaurentSeries K) L := by
    rw [Nat.card_eq_fintype_card]
    exact AlgEquiv.card_le
  have hcard := hhigh.antisymm (hlow.trans orderOf_le_card)
  have hord := (orderOf_le_card.trans hhigh).antisymm hlow
  refine ⟨IsGalois.of_card_aut_eq_finrank _ _ hcard, σ, hord, ?_, hu, ?_⟩
  · intro τ
    have htop : Subgroup.zpowers σ = ⊤ := by
      rw [← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers, hord, hcard]
    rw [← Submonoid.mem_powers_iff, mem_powers_iff_mem_zpowers, htop]
    exact Subgroup.mem_top τ
  · intro a n
    have hint (b : integralClosure (PowerSeries K) L) (hb : b.val = σ a.val) :
        c.integerEquiv b = rescale ζ (c.integerEquiv a) := by
      apply IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
      rw [c.integer_map, hb, hσ _ _ (c.integer_map a).symm]
    rw [hint _ rfl, coeff_rescale]

end Langlands.LocalField.TameLaurent
