import Langlands.Endoscopy.Weighted.ShiftArc
import Langlands.LocalField.RingEquivTransport

/-! # A common parameter for logarithmic lines at all residue characteristics -/

noncomputable section
open Filter Topology Langlands.LocalField Langlands.CharZeroLocalField
open scoped Polynomial
namespace Langlands.Endoscopy.Weighted.LogGerm

universe t
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I : Type} [Fintype I] {S : Finset (I → ℤ)}

local notation "A" => residueNormalizedAbsoluteValue F
local notation "p" => residueChar F

open private radius_spec from Langlands.Endoscopy.Weighted.LogGermRigidityProof

theorem isRadius_coordinateRadius : IsRadius (coordinateRadius (F := F) (I := I)) :=
  radius_spec

namespace LogLine
open Unramified

/-- A parameter normalized by the signed derivative. The exceptional terms
where the formula gives zero have no effect on the germ. -/
def scaledUnit (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (d : ℤ) (k : ℕ) : Fˣ := by
  classical
  let y : F := 1 + (residueChar F : F) ^ k / (2 * (d : F))
  exact if h : y = 0 then 1 else Units.mk0 y h

variable [CharZero F]

theorem scaledUnit_spec (d : ℤ) : Tendsto (scaledUnit F d) atTop (𝓝 1) ∧
    ∀ᶠ k in atTop, (scaledUnit F d k : F) = 1 + (p : F) ^ k / (2 * (d : F)) := by
  have ht := (valuation_lt_one_iff_tendsto_pow _).mp (valuation_residueChar_lt_one F)
  let y (k : ℕ) := 1 + (p : F) ^ k / (2 * (d : F))
  have hy : Tendsto y atTop (𝓝 1) := by
    simpa [y] using (ht.div_const (2 * (d : F))).const_add 1
  have he : ∀ᶠ k in atTop, (scaledUnit F d k : F) = y k := by
    filter_upwards [hy.eventually (residueNormalizedAbsoluteValue_eventually_eq one_ne_zero)]
      with k hk
    have hn : y k ≠ 0 := fun h => by simp [h] at hk
    simp only [scaledUnit, y, dite_eq_right (show 1 + (p : F) ^ k / (2 * (d : F)) ≠ 0 from hn),
      Units.val_mk0]
  exact ⟨Units.isEmbedding_val₀.isInducing.tendsto_nhds_iff.mpr
    (hy.congr' (he.mono fun _ h => h.symm)), he⟩

/-- The symmetric difference has differential `2*n` at the identity. -/
theorem signed_distance (n : ℤ) :
    ∀ᶠ x in 𝓝 (1 : Fˣ), A (((x ^ n : Fˣ) : F) - ((x ^ n : Fˣ) : F)⁻¹) =
      A (2 * (n : F)) * A ((x : F) - 1) := by
  have ht : Tendsto (fun x : Fˣ => ((x ^ n : Fˣ) : F)) (𝓝 1) (𝓝 1) := by
    have hc : Continuous fun x : Fˣ => ((x ^ n : Fˣ) : F) := by fun_prop
    simpa using hc.tendsto 1
  filter_upwards [ht.eventually (residueNormalizedAbsoluteValue_eventually_eq one_ne_zero),
    zpow_distance (F := F) (n + n)] with x hx hd
  have h : (((x ^ n : Fˣ) : F) - ((x ^ n : Fˣ) : F)⁻¹) * ((x ^ n : Fˣ) : F) =
      ((x ^ (n + n) : Fˣ) : F) - 1 := by
    rw [sub_mul, inv_mul_cancel₀ (Units.ne_zero _), zpow_add, Units.val_mul]
  have he := congrArg (residueNormalizedAbsoluteValue F) h
  rwa [map_mul, hx, map_one, mul_one, hd, Int.cast_add, ← two_mul] at he

variable (L : LogLine (residueChar F) S)

def scaledPoint (k : ℕ) : Torus F I := L.line (fun _ => scaledUnit F L.d k)

theorem scaledPoint_near : Tendsto L.scaledPoint atTop (𝓝 1) := by
  apply tendsto_pi_nhds.mpr
  intro i
  change Tendsto (fun k => eval (fun _ => L.w i) (fun _ : Unit => scaledUnit F L.d k))
    atTop (𝓝 (1 : Fˣ))
  simpa [eval] using (scaledUnit_spec (F := F) L.d).1.zpow (L.w i)

private theorem abs_int_unit {m : ℤ} (hm : ¬ (p : ℤ) ∣ m) : A (m : F) = 1 := by
  have h0 : (m : F) ≠ 0 := Int.cast_ne_zero.mpr fun h => hm (h ▸ dvd_zero _)
  refine residueNormalizedAbsoluteValue_unit F (Units.mk0 (m : F) h0) ?_
  rw [Valuation.mem_unitGroup_iff]
  change ValuativeRel.valuation F (m : F) = 1
  have h := valuation_natCast_eq_one F (mt Int.natCast_dvd.mpr hm)
  rcases m.natAbs_eq with e | e
  · rw [e, Int.cast_natCast]
    exact h
  · rw [e, Int.cast_neg, Valuation.map_neg, Int.cast_natCast]
    exact h

/-- Every signed root difference has the same absolute value, including
when the common factor or two has positive valuation. -/
theorem scaledPoint_abs : ∀ᶠ k in atTop, ∀ α ∈ S,
    A ((eval α (L.scaledPoint k) : F) - (eval α (L.scaledPoint k) : F)⁻¹) = A (p : F) ^ k := by
  apply (eventually_all_finite S.finite_toSet).mpr
  intro α hα
  obtain ⟨m, hm, he⟩ := L.factor α hα
  obtain ⟨ht, hv⟩ := scaledUnit_spec (F := F) L.d
  filter_upwards [ht.eventually (signed_distance (F := F) (L.d * m)), hv] with k hk hkv
  have hx : eval α (L.scaledPoint k) = scaledUnit F L.d k ^ (L.d * m) := by
    rw [scaledPoint, L.eval_line he, zpow_mul]
    simp [eval]
  have hd : A (2 * (L.d : F)) ≠ 0 := (A).ne_zero (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr L.ne))
  rw [hx, hk, Int.cast_mul, ← mul_assoc, map_mul, abs_int_unit hm, mul_one, hkv,
    add_sub_cancel_left, map_div₀, map_pow, mul_div_cancel₀ _ hd]

theorem scaledPoint_regular : ∀ᶠ k in atTop, ∀ α ∈ S, eval α (L.scaledPoint k) ≠ 1 := by
  have h0 := (A).pos (Nat.cast_ne_zero.mpr (residueChar_prime F).ne_zero)
  filter_upwards [L.scaledPoint_abs] with k hk α hα he
  have h := (hk α hα).symm ▸ pow_pos h0 k
  simp [he] at h

private theorem scaled_polynomial {v : Torus F I → ℂ} (hv : v ∈ positiveSpan F S) :
    ∃ P : ℂ[X], P.eval 0 = 0 ∧ ∀ᶠ k in atTop, v (L.scaledPoint k) = P.eval (k : ℂ) := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨n, hn, α, hα, rfl⟩ := hv
    refine ⟨(Polynomial.X * Polynomial.C (Real.log (A (p : F)) : ℂ)) ^ n, by simp [hn.ne'], ?_⟩
    filter_upwards [L.scaledPoint_abs] with k hk
    have he (i : Fin n) := hk (α i) (hα.1 i)
    simp [monomial, he, Real.log_pow]
    rw [mul_comm]
  | zero => exact ⟨0, by simp, Eventually.of_forall fun _ => by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨P, hp, hv⟩ := hv
    obtain ⟨Q, hq, hw⟩ := hw
    refine ⟨P + Q, by simp [hp, hq], ?_⟩
    filter_upwards [hv, hw] with k hk hk' using by simp [hk, hk']
  | smul c v _ hv =>
    obtain ⟨P, hp, hv⟩ := hv
    refine ⟨c • P, by simp [Polynomial.eval_smul, hp], ?_⟩
    filter_upwards [hv] with k hk using by simp [Polynomial.eval_smul, hk]

/-- An admissible sequence with a fixed parameter, independent of any
lower bound on the residue characteristic. -/
def scaledArc : ShiftArc F S where
  a := L.scaledPoint
  near := L.scaledPoint_near
  admissible := by
    obtain ⟨c, hc, ha⟩ := L.admissible
    refine ⟨c, hc, ?_⟩
    filter_upwards [L.scaledPoint_near.eventually ha, L.scaledPoint_regular] with k hk hr
    exact hk ⟨_, rfl⟩ hr
  polynomial := by
    rintro f c ⟨v, hv, he⟩
    obtain ⟨P, hp, hh⟩ := L.scaled_polynomial hv
    refine ⟨Polynomial.C c + P, by simp [hp], ?_⟩
    filter_upwards [L.scaledPoint_near.eventually he, L.scaledPoint_regular, hh] with k hk hr hk'
    rw [hk hr, hk', Polynomial.eval_add, Polynomial.eval_C]

/-- The sequence is functorial for maps carrying the direction to the
specified target direction with the same multiplier. -/
theorem map_scaledArc {J : Type} [Fintype J] {S' : Finset (J → ℤ)} (D : J → I → ℤ)
    (M : LogLine (residueChar F) S') (hd : M.d = L.d)
    (hw : ∀ j, M.w j = ∑ i, D j i * L.w i) (k : ℕ) :
    torusMap D (L.scaledArc.a k) = M.scaledArc.a k := by
  funext j
  change eval (D j) (L.line (fun _ => scaledUnit F L.d k)) =
    eval (fun _ => M.w j) (fun _ : Unit => scaledUnit F M.d k)
  rw [line, eval_torusMap]
  simp only [eval, pullChar, Fintype.prod_unique, hd, hw]
  simp_rw [mul_comm (L.w _) (D j _)]

end LogLine

theorem ShiftArc.separates (T : ShiftArc F S) : SeparatesConstants F S := by
  intro c v hv he
  obtain ⟨P, hp, hP⟩ := T.polynomial (fun _ => c) 0 ⟨v, hv, by simpa using he⟩
  have h : T.Approximates (fun _ => c) P := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hP] with k hk
    exact (sub_eq_zero.mpr hk).symm
  have h' : T.Approximates (fun _ => c) (Polynomial.C c) := by
    simp [ShiftArc.Approximates]
  simpa [T.unique h h' (Eventually.of_forall fun _ => rfl)] using hp

end Langlands.Endoscopy.Weighted.LogGerm
