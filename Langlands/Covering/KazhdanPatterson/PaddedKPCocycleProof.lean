import Langlands.Covering.KazhdanPatterson.PaddedKPCocycleStatement
import Langlands.Covering.KazhdanPatterson.BLSBlockRestrictionProof

/-! # The normalized cocycle pulled back by determinant padding -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (determinant)
open GeneralLinear.Iwasawa (diagonalUnits)

attribute [local instance] trivialCoefficientAction

universe u

private theorem pairing_zpow {F A : Type u} [Field F] [CommGroup A]
    (H : Fˣ →* Fˣ →* A) (x y : Fˣ) (a b : ℤ) :
    H (x ^ a) (y ^ b) = H x y ^ (a * b) := by
  rw [map_zpow H x a, MonoidHom.zpow_apply, map_zpow (H x), ← zpow_mul, mul_comm b a]

private theorem zpow_eq_of_exponent_modEq {A : Type u} [CommGroup A] (n : ℕ) (x : A)
    (hx : x ^ n = 1) {a b : ℤ} (hab : a ≡ b [ZMOD (n : ℤ)]) : x ^ (a + 1) = x ^ (b + 1) := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hab
  have he : b + 1 = a + 1 + (n : ℤ) * k := by omega
  rw [he, zpow_add x (a + 1), zpow_mul, zpow_natCast, hx, one_zpow, mul_one]

/-- The retained padding factors give the stated exponent, and congruent parameters
act by the same power on the finite-exponent coefficient group. -/
theorem paddedKPCocycle : PaddedKPCocycleStatement.{u} := by
  intro F A _ _ r s hr exponents hex hc hc' ρ ρ' n hn hA H c hTor hskew hρ hρ' hmod g h
  have hsnoc : ∃ (t : Fin s → ℤ) (z : ℤ), exponents = Fin.snoc t z := by
    exact ⟨Fin.init exponents, exponents (Fin.last s), (Fin.snoc_init_self exponents).symm⟩
  obtain ⟨t, z, rfl⟩ := hsnoc
  let p := partialDeterminantPadding (R := F) (r := r) t
  let σ := steinbergKPCocycle hc' ρ' n hn hA H 0
  let κ := steinbergKPCocycle hc ρ n hn hA H 0
  let I := intervalCoordinateEmbedding 0 (by omega : 0 + r ≤ r + s)
  let J := intervalCoordinateEmbedding r (le_refl (r + s))
  let i := glCoordinateEmbedding (R := F) I
  let j := glCoordinateEmbedding (R := F) J
  let d (x : GeneralLinear r F) (k : Fin s) : Fˣ := determinant x ^ t k
  let B := H (determinant g) (determinant h)
  let T := ∑ k, t k
  have hs (i : Fin (r + s)) (x y : Fˣ) : ρ' (typeASteinbergDefect (TypeARoot.simple i) x y) = H⁻¹ x y := hρ' _ _ _
  have hskewInv (x y : Fˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
    change (H x y)⁻¹ * (H y x)⁻¹ = 1
    simpa only [mul_inv_rev, mul_comm, inv_one] using congrArg Inv.inv (hskew x y)
  have hfirst : σ (i g, i h) = κ (g, h) :=
    blsBlockRestriction 0 hr (by omega) hc hc' ρ ρ' n hn hA H 0 hTor hskew hρ hρ' g h
  have htail : σ (j (diagonalUnits (d g)), j (diagonalUnits (d h))) = B ^ paddingCrossExponent t := by
    rw [show j (diagonalUnits (d g)) = _ from glCoordinateEmbedding_diagonalUnits J (d g),
      show j (diagonalUnits (d h)) = _ from glCoordinateEmbedding_diagonalUnits J (d h)]
    change steinbergKPCocycle hc' ρ' n hn hA H 0 _ = _
    rw [steinbergKPCocycle_diagonal hc' ρ' n hn hA H 0 hs hskewInv,
      torusPairing_coordinateDiagonal_zero H J (intervalCoordinateEmbedding_strictMono r _) (d g) (d h)]
    exact torusPairing_determinantPowers H t (determinant g) (determinant h)
  have hdetTail : determinant (diagonalUnits (d h)) = determinant h ^ T := by
    rw [determinant_diagonalUnits, diagonalDeterminant_apply]
    exact prod_const_zpow Finset.univ (determinant h) t
  have hprod : σ (p g, p h) = κ (g, h) * B ^ paddingCrossExponent t * B ^ T := by
    rw [show p g = i g * j (diagonalUnits (d g)) from partialDeterminantPadding_eq_blockProduct t g,
      show p h = i h * j (diagonalUnits (d h)) from partialDeterminantPadding_eq_blockProduct t h]
    have hh := steinbergKPCocycle_zero_blockProduct hc' ρ' n hn hA H hs hskewInv 0 r (by omega)
      (le_refl (r + s)) (by omega : 0 + r ≤ r) g h (diagonalUnits (d g)) (diagonalUnits (d h))
    change σ (i g * j (diagonalUnits (d g)), i h * j (diagonalUnits (d h))) =
      σ (i g, i h) * σ (j (diagonalUnits (d g)), j (diagonalUnits (d h))) *
        H (determinant g) (determinant (diagonalUnits (d h))) at hh
    rw [hh, hfirst, htail, hdetTail, map_zpow]
  have hχ : H (determinant (p g)) (determinant (p h)) ^ (-1 : ℤ) = B ^ (-(1 + T) ^ 2) := by
    simp only [p, determinant_partialDeterminantPadding]
    rw [pairing_zpow, ← zpow_mul]
    congr 1
    change (1 + T) * (1 + T) * (-1) = -(1 + T) ^ 2
    ring
  have hpad : paddedDeterminantCocycle (r := r) (s := s + 1) (steinbergBruhatSLCocycle hc' ρ' n hn hA)
      (Fin.snoc t z) hex (g, h) = κ (g, h) * B ^ paddingExponent (Fin.snoc t z) := by
    rw [paddedDeterminantCocycle_snoc_apply, steinbergBruhatSLCocycle_pullback _ _ _ _ _ H]
    change σ (p g, p h) * H (determinant (p g)) (determinant (p h)) ^ (-1 : ℤ) = _
    rw [hprod, hχ, paddingExponent_snoc_eq_retained t z hex]
    rw [mul_assoc (κ (g, h)), mul_assoc (κ (g, h)), ← zpow_add, ← zpow_add]
    rfl
  rw [hpad]
  let L := steinbergBruhatSLCocycle hc ρ n hn hA
  change (L (determinantEmbedding g, determinantEmbedding h) * B ^ ((0 : ℤ) + 1)) *
      B ^ paddingExponent (Fin.snoc t z) = L (determinantEmbedding g, determinantEmbedding h) * B ^ (c + 1)
  rw [zero_add, mul_assoc, ← zpow_add, add_comm 1, zpow_eq_of_exponent_modEq n B (hA B) hmod]

end Langlands.KazhdanPatterson
