import Langlands.Covering.KazhdanPatterson.TorusMaximalIsotropic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The diagonal center as scalar times power coordinates -/

namespace Langlands.KazhdanPatterson

variable {U A : Type*} [CommGroup U] [CommGroup A] {r : ℕ}
  (H : U →* U →* A) (c : ℤ) (n : ℕ)
  (hskew : ∀ a b, H b a = (H a b)⁻¹) (hA : ∀ a : A, a ^ n = 1)
  (hrad : ∀ a : U, (∀ b, H a b = 1) ↔ ∃ u : U, u ^ n = a)

/-- Tuples that are a scalar satisfying the scalar-center condition
    times a tuple of `n`-th powers. -/
def torusScalarPowerSubgroup (r : ℕ) : Subgroup (Fin r → U) :=
  let P := (powMonoidHom n : U →* U).range
  scalarPiSubgroup P (P.comap (zpowGroupHom ((r : ℤ) - 1 + 2 * r * c)))

include hskew hA hrad

/-- The diagonal radical consists of a scalar satisfying the scalar-center
    condition multiplied by a tuple of `n`-th powers. -/
theorem mem_torusRadical_iff_scalar_mul_powers (t : Fin r → U) :
    t ∈ torusRadical H c ↔
      ∃ (δ : U) (v : Fin r → U), t = (fun _ => δ) * v ^ n ∧
        δ ^ ((r : ℤ) - 1 + 2 * r * c) ∈ (powMonoidHom n : U →* U).range := by
  let P := (powMonoidHom n : U →* U).range
  let Q := QuotientGroup.mk' P
  constructor
  · intro ht
    let δ := diagonalDeterminant t ^ (2 * c + 1)
    have hp (i : Fin r) : ∃ u : U, u ^ n = δ / t i :=
      (hrad _).mp ((mem_torusRadical_iff_coordinate H hskew c t).mp ht i)
    choose u hu using hp
    let v : Fin r → U := fun i => (u i)⁻¹
    have hv (i : Fin r) : t i = δ * v i ^ n := by
      change t i = δ * (u i)⁻¹ ^ n
      rw [inv_pow, hu i, inv_div, ← mul_div_assoc, mul_comm δ, mul_div_cancel_right]
    have hQ (i : Fin r) : Q (t i) = Q δ := by
      have hm : v i ^ n ∈ P := ⟨v i, rfl⟩
      have hn : Q (v i ^ n) = 1 := (QuotientGroup.eq_one_iff _).mpr hm
      rw [hv i, map_mul, hn, mul_one]
    have hdet : Q (diagonalDeterminant t) = Q δ ^ r := by
      rw [diagonalDeterminant_apply, map_prod]
      simp only [hQ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hδ : Q δ ^ ((r : ℤ) * (2 * c + 1)) = Q δ := by
      have h1 : Q δ = (Q δ ^ r) ^ (2 * c + 1) := by
        rw [← hdet]
        exact map_zpow Q _ _
      calc Q δ ^ ((r : ℤ) * (2 * c + 1)) = (Q δ ^ r) ^ (2 * c + 1) := by
            rw [zpow_mul, zpow_natCast]
        _ = Q δ := h1.symm
    refine ⟨δ, v, funext hv, (QuotientGroup.eq_one_iff _).mp ?_⟩
    change Q (δ ^ ((r : ℤ) - 1 + 2 * r * c)) = 1
    rw [map_zpow, show (r : ℤ) - 1 + 2 * r * c = (r : ℤ) * (2 * c + 1) - 1 by ring,
      zpow_sub, zpow_one, hδ, mul_inv_cancel]
  · rintro ⟨δ, v, rfl, hδ⟩
    refine Subgroup.mul_mem _ ?_ ?_
    · apply (mem_torusRadical_iff H c _).mpr
      intro s
      rw [torusCommutatorPairing_const_left H hskew]
      change (H.flip (diagonalDeterminant s) δ) ^ ((r : ℤ) - 1 + 2 * r * c) = 1
      rw [← map_zpow]
      obtain ⟨u, hu⟩ := hδ
      exact (hrad _).mpr ⟨u, hu⟩ _
    · apply (mem_torusRadical_iff H c _).mpr
      intro s
      rw [map_pow, MonoidHom.pow_apply, hA]

/-- The diagonal torus commutator radical equals the subgroup of
    scalars satisfying the scalar-center condition times power tuples. -/
theorem torusRadical_eq_scalarPowerSubgroup :
    torusRadical (r := r) H c = torusScalarPowerSubgroup c n r := by
  ext t
  rw [mem_torusRadical_iff_scalar_mul_powers H c n hskew hA hrad]
  change (∃ (δ : U) (v : Fin r → U), t = (fun _ => δ) * v ^ n ∧
      δ ^ ((r : ℤ) - 1 + 2 * r * c) ∈ (powMonoidHom n : U →* U).range) ↔
    ∃ δ : U, δ ^ ((r : ℤ) - 1 + 2 * r * c) ∈ (powMonoidHom n : U →* U).range ∧
      ∀ i, t i / δ ∈ (powMonoidHom n : U →* U).range
  constructor
  · rintro ⟨δ, v, rfl, hδ⟩
    refine ⟨δ, hδ, fun i => ⟨v i, ?_⟩⟩
    change v i ^ n = δ * v i ^ n / δ
    rw [mul_comm δ, mul_div_cancel_right]
  · rintro ⟨δ, hδ, hi⟩
    choose v hv using hi
    refine ⟨δ, v, funext fun i => ?_, hδ⟩
    change t i = δ * v i ^ n
    rw [show v i ^ n = t i / δ from hv i, mul_comm δ, div_mul_cancel]

end Langlands.KazhdanPatterson
