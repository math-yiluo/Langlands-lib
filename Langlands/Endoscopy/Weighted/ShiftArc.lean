import Langlands.Endoscopy.Weighted.LogLine
import Langlands.Endoscopy.Weighted.UnitSpecializationProof

/-! # A common admissible sequence for logarithmic expansions -/

noncomputable section
open Filter Topology Langlands.LocalField Langlands.CharZeroLocalField
open scoped Polynomial

namespace Langlands.Endoscopy.Weighted.LogGerm
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I : Type} [Fintype I] {S : Finset (I → ℤ)}

/-- One sequence for all expansions in the given family of characters.
The domain condition uses a single positive parameter on a tail. -/
structure ShiftArc (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (S : Finset (I → ℤ)) where
  a : ℕ → Torus F I
  near : Tendsto a atTop (𝓝 1)
  admissible : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, a k ∈ domain S coordinateRadius c
  polynomial : ∀ (f : Torus F I → ℂ) (c : ℂ), HasConstantTerm S f c →
    ∃ P : ℂ[X], P.eval 0 = c ∧ ∀ᶠ k in atTop, f (a k) = P.eval (k : ℂ)

variable [CharZero F]

namespace LogLine
open Unramified
local notation "A" => residueNormalizedAbsoluteValue F

private theorem pow_distance (n : ℕ) :
    ∀ᶠ x in 𝓝 (1 : Fˣ), A (((x ^ n : Fˣ) : F) - 1) = A (n : F) * A ((x : F) - 1) := by
  by_cases hn : n = 0
  · simp [hn]
  have ht : Tendsto (fun x : Fˣ => ∑ j ∈ Finset.range n, (x : F) ^ j) (𝓝 1) (𝓝 (n : F)) := by
    have hc : Continuous (fun x : Fˣ => ∑ j ∈ Finset.range n, (x : F) ^ j) := by fun_prop
    simpa using hc.tendsto 1
  filter_upwards [ht.eventually
    (residueNormalizedAbsoluteValue_eventually_eq (Nat.cast_ne_zero.mpr hn))] with x hx
  rw [Units.val_pow_eq_pow_val, ← geom_sum_mul, map_mul, hx]

/-- The norm of the differential gives the exact change of distance to one. -/
theorem zpow_distance (n : ℤ) :
    ∀ᶠ x in 𝓝 (1 : Fˣ), A (((x ^ n : Fˣ) : F) - 1) = A (n : F) * A ((x : F) - 1) := by
  have ht : Tendsto (fun x : Fˣ => (x : F)) (𝓝 1) (𝓝 1) := Units.continuous_val.tendsto 1
  filter_upwards [pow_distance (F := F) n.natAbs,
    ht.eventually (residueNormalizedAbsoluteValue_eventually_eq one_ne_zero)] with x hx hu
  rcases n.natAbs_eq with h | h
  · rw [h, zpow_natCast, Int.cast_natCast]
    exact hx
  · rw [h, zpow_neg, zpow_natCast, Int.cast_neg, map_neg_eq_map, Int.cast_natCast, ← hx]
    have hy : A (((x ^ n.natAbs : Fˣ) : F)) = 1 := by
      rw [Units.val_pow_eq_pow_val, map_pow, hu, map_one, one_pow]
    generalize (x ^ n.natAbs : Fˣ) = y at hy ⊢
    have he : (((y⁻¹ : Fˣ) : F) - 1) * y = -((y : F) - 1) := by
      rw [sub_mul, Units.inv_mul, one_mul, neg_sub]
    have he' := congrArg (residueNormalizedAbsoluteValue F) he
    rwa [map_mul, hy, mul_one, map_neg_eq_map] at he'

variable (L : LogLine (residueChar F) S)

private theorem exponent_abs {α : I → ℤ} (hα : α ∈ S) :
    A ((∑ i, α i * L.w i : ℤ) : F) = A (L.d : F) := by
  obtain ⟨m, hm, he⟩ := L.factor α hα
  have h0 : (m : F) ≠ 0 := Int.cast_ne_zero.mpr fun h => hm (h ▸ dvd_zero _)
  have hu : A (m : F) = 1 := by
    refine residueNormalizedAbsoluteValue_unit F (Units.mk0 (m : F) h0) ?_
    rw [Valuation.mem_unitGroup_iff]
    change ValuativeRel.valuation F (m : F) = 1
    have h := valuation_natCast_eq_one F (mt Int.natCast_dvd.mpr hm)
    rcases m.natAbs_eq with e | e
    · rw [e, Int.cast_natCast]
      exact h
    · rw [e, Int.cast_neg, Valuation.map_neg, Int.cast_natCast]
      exact h
  rw [he, Int.cast_mul, map_mul, hu, mul_one]

omit [CharZero F] in
private theorem coordinate_relation (α : I → ℤ) (i : I) (x : Torus F Unit) :
    (L.line x i) ^ (∑ j, α j * L.w j) = (eval α (L.line x)) ^ L.w i := by
  rw [line, eval_torusMap]
  change (eval (fun _ => L.w i) x) ^ _ = _
  simp only [eval, pullChar, Fintype.prod_unique]
  simp_rw [mul_comm (L.w _) (α _)]
  exact zpow_comm _ _ _

private theorem distance_formula {α : I → ℤ} (hα : α ∈ S) :
    ∀ᶠ b in 𝓝 (1 : Torus F I), b ∈ Set.range L.line →
      A (L.d : F) * coordinateRadius b =
        (∑ i, A (L.w i : F)) * A ((eval α b : F) - 1) := by
  have ht : Tendsto (eval (F := F) α) (𝓝 1) (𝓝 1) := by
    have hc : Continuous (eval (F := F) α) :=
      continuous_finsetProd _ fun i _ => (continuous_apply i).zpow (α i)
    simpa [eval] using hc.tendsto 1
  have he (i : I) : ∀ᶠ b in 𝓝 (1 : Torus F I), b ∈ Set.range L.line →
      A (L.d : F) * A ((b i : F) - 1) = A (L.w i : F) * A ((eval α b : F) - 1) := by
    have hi : Tendsto (fun b : Torus F I => b i) (𝓝 1) (𝓝 1) := (continuous_apply i).tendsto 1
    filter_upwards [hi.eventually (zpow_distance (∑ j, α j * L.w j)),
      ht.eventually (zpow_distance (L.w i))] with b hb he
    rintro ⟨x, rfl⟩
    rw [← L.exponent_abs hα, ← hb, ← he, L.coordinate_relation]
  filter_upwards [eventually_all.mpr he] with b hb h
  rw [coordinateRadius, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => hb i h

theorem admissible :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b in 𝓝 (1 : Torus F I), b ∈ Set.range L.line →
      (∀ α ∈ S, eval α b ≠ 1) → b ∈ domain S coordinateRadius c := by
  let B := ∑ i, A (L.w i : F)
  have hb : 0 < B + 1 := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ => (A).nonneg _) zero_lt_one
  refine ⟨A (L.d : F) / (B + 1), div_pos ((A).pos (Int.cast_ne_zero.mpr L.ne)) hb, ?_⟩
  filter_upwards [(eventually_all_finite S.finite_toSet).mpr (fun _ h => L.distance_formula h)]
    with b h hr hreg α hα
  have hpos : 0 < A ((eval α b : F) - 1) :=
    (A).pos (sub_ne_zero.mpr fun he => hreg α hα (Units.ext he))
  rw [div_mul_eq_mul_div, div_lt_iff₀ hb, h α hα hr, mul_add, mul_one, mul_comm _ B]
  exact lt_add_of_pos_right _ hpos

include L in
theorem exists_shiftArc (hp : 5 < residueChar F) : Nonempty (ShiftArc F S) := by
  obtain ⟨a, ha, hreg, hpoly⟩ := L.recovery hp
  obtain ⟨c, hc, hh⟩ := L.admissible
  refine ⟨⟨_, ha, ⟨c, hc, ?_⟩, hpoly⟩⟩
  filter_upwards [ha.eventually hh, hreg] with k hk hk'
  exact hk ⟨a k, rfl⟩ hk'

end LogLine

namespace ShiftArc
variable (T : ShiftArc F S) {f g : Torus F I → ℂ} {P Q : ℂ[X]} {c : ℂ}

/-- The values of `f` on this sequence differ from `P(k)` by a null sequence. -/
def Approximates (f : Torus F I → ℂ) (P : ℂ[X]) : Prop :=
  Tendsto (fun k => f (T.a k) - P.eval (k : ℂ)) atTop (𝓝 0)

theorem regular : ∀ᶠ k in atTop, ∀ α ∈ S, eval α (T.a k) ≠ 1 := by
  obtain ⟨r, hr, ha⟩ := T.admissible
  filter_upwards [ha] with k hk α hα h
  have hlt := hk α hα
  rw [h, Units.val_one, sub_self, map_zero] at hlt
  exact hlt.not_ge (mul_nonneg hr.le ((radialUniqueness F I).1.1 _))

theorem tendsto_error (h : Equivalent S coordinateRadius f g) :
    Tendsto (fun k => f (T.a k) - g (T.a k)) atTop (𝓝 0) := by
  obtain ⟨r, hr, hs⟩ := h
  obtain ⟨b, hb, ha⟩ := T.admissible
  obtain ⟨B, _, hB⟩ := hs b hb
  have ht := (((radialUniqueness F I).1.2.comp T.near).rpow_const (Or.inr hr.le)).const_mul B
  rw [Real.zero_rpow hr.ne', mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [T.near.eventually hB, ha] with k hk hk'
  exact hk hk'

theorem expansion (h : Expansion S coordinateRadius f c) :
    ∃ P : ℂ[X], P.eval 0 = c ∧ T.Approximates f P := by
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨P, hP, hh⟩ := T.polynomial g c hg
  refine ⟨P, hP, (T.tendsto_error he).congr' ?_⟩
  filter_upwards [hh] with k hk using by rw [hk]

omit [CharZero F] in
theorem unique (hf : T.Approximates f P) (hg : T.Approximates g Q)
    (he : ∀ᶠ k in atTop, f (T.a k) = g (T.a k)) : P = Q := by
  have ht : Tendsto (fun k : ℕ => (P - Q).eval (k : ℂ)) atTop (𝓝 0) := by
    have hd := Tendsto.sub hg hf
    rw [sub_zero] at hd
    refine hd.congr' ?_
    filter_upwards [he] with k hk
    rw [hk, Polynomial.eval_sub]
    ring
  apply sub_eq_zero.mp
  by_cases hd : 0 < (P - Q).degree
  · have hz : Tendsto (fun k : ℕ => ‖(k : ℂ)‖) atTop atTop := by
      simpa using (tendsto_natCast_atTop_atTop (R := ℝ))
    exact False.elim (not_tendsto_atTop_of_tendsto_nhds ht.norm ((P - Q).tendsto_norm_atTop hd hz))
  · rw [Polynomial.eq_C_of_degree_le_zero (le_of_not_gt hd)] at ht ⊢
    simp only [Polynomial.eval_C] at ht
    rw [tendsto_nhds_unique tendsto_const_nhds ht, map_zero]

end ShiftArc
end Langlands.Endoscopy.Weighted.LogGerm
