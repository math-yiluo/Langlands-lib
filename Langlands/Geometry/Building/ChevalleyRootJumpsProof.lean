import Langlands.Geometry.Building.ChevalleyRootJumps

/-! # The adjusted quadratic Chevalley jump formulas -/

noncomputable section

universe u v

open Langlands.GroupScheme.SU3Root

namespace Langlands.Geometry.Building

private theorem translate_valueLattice_iff {step a r : ℝ} (ha : a ∈ valueLattice step) :
    r + a ∈ valueLattice step ↔ r ∈ valueLattice step := by
  obtain ⟨m, hm⟩ := ha
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n - m, by push_cast; linear_combination hn - hm⟩
  · rintro ⟨n, hn⟩
    exact ⟨n + m, by push_cast; linear_combination hn + hm⟩

variable {E : Type u} {L : Type v} [Field E] [Field L] [Algebra E L]
  [Algebra.IsQuadraticExtension E L] [Algebra.IsSeparable E L]

local notation "σ" => conjugation E L
local notation "ι" => fieldInvolution E L

private theorem mu_eq_of_traceOne_max {ω : AddValuation L (WithTop ℝ)}
    {t : L} {m : ℝ} (ht : t + σ t = 1) (hm : ω t = (m : WithTop ℝ))
    (hmax : ∀ y : L, y + σ y = 1 → ω y ≤ ω t) : mu E L ω = m := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨t, ht, hm⟩, ?_⟩
  rintro r ⟨y, hy, hr⟩
  exact WithTop.coe_le_coe.mp (hr ▸ hm ▸ hmax y hy)

private theorem exists_traceOne_max_of_valueLattice (ω : AddValuation L (WithTop ℝ))
    {step : ℝ} (hstep : 0 < step) (hinv : ∀ z, ω (σ z) = ω z)
    (hL : realValueSet ω = valueLattice step) :
    ∃ t : L, t + σ t = 1 ∧ (∀ y : L, y + σ y = 1 → ω y ≤ ω t) ∧
      ω t = (mu E L ω : WithTop ℝ) := by
  let scaled := rescaleValuation ω step⁻¹ (inv_pos.mpr hstep)
  have hscaled_inv (z : L) : scaled (σ z) = scaled z := by
    change scaleTop _ (ω (σ z)) = scaleTop _ (ω z)
    rw [hinv]
  have hint (z : L) (hz : z ≠ 0) : ∃ n : ℤ, scaled z = ((n : ℝ) : WithTop ℝ) := by
    obtain ⟨r, hr⟩ := exists_omega_eq_coe ω hz
    have hmem : r ∈ realValueSet ω := ⟨z, hr⟩
    rw [hL] at hmem
    obtain ⟨n, rfl⟩ := hmem
    refine ⟨n, ?_⟩
    change scaleTop _ (ω z) = _
    rw [hr, scaleTop_coe, WithTop.coe_eq_coe, ← mul_left_comm, inv_mul_cancel₀ (ne_of_gt hstep),
      mul_one]
  obtain ⟨t, ht, hmax⟩ := exists_maximal_traceOne_of_integer_values scaled hscaled_inv hint
  have hmax' (y : L) (hy : y + σ y = 1) : ω y ≤ ω t :=
    (scaleTop_strictMono (inv_pos.mpr hstep)).le_iff_le.mp (hmax y hy)
  have ht0 : t ≠ 0 := by
    intro h
    simp [h] at ht
  obtain ⟨m, hm⟩ := exists_omega_eq_coe ω ht0
  exact ⟨t, ht, hmax', by rw [mu_eq_of_traceOne_max ht hm hmax', hm]⟩

private theorem centralJumpValues_of_equal_lattices {ω : AddValuation L (WithTop ℝ)}
    {step : ℝ} (hL : realValueSet ω = valueLattice step)
    (hE : quadraticBaseValueSet (E := E) ω = valueLattice step) :
    Parameters.centralJumpValues (c := ι) ω = valueLattice step := by
  ext r
  rw [Parameters.mem_centralJumpValues_iff_traceZero, ← hL]
  constructor
  · rintro ⟨y, -, -, hyr⟩
    exact ⟨y, hyr⟩
  · intro hr
    rw [hL] at hr
    obtain ⟨n, rfl⟩ := hr
    let z := traceZeroElement E L
    obtain ⟨s, hs⟩ := exists_omega_eq_coe ω (traceZeroElement_ne_zero E L)
    have hsz : s ∈ realValueSet ω := ⟨z, hs⟩
    rw [hL] at hsz
    obtain ⟨m, rfl⟩ := hsz
    have hd : (n : ℝ) * step - (m : ℝ) * step ∈ quadraticBaseValueSet (E := E) ω := by
      rw [hE]
      exact ⟨n - m, by push_cast; ring⟩
    obtain ⟨x, hx⟩ := hd
    have hx0 : algebraMap E L x ≠ 0 := ω.ne_top_iff.mp (hx.trans_ne WithTop.coe_ne_top)
    refine ⟨algebraMap E L x * z, mul_ne_zero hx0 (traceZeroElement_ne_zero E L), ?_, ?_⟩
    · change algebraMap E L x * z + σ (algebraMap E L x * z) = 0
      rw [map_mul, AlgEquiv.commutes, ← mul_add, traceZeroElement_add E L, mul_zero]
    · rw [ω.map_mul, hx, hs, ← WithTop.coe_add, sub_add_cancel]

private theorem adjustedDoubleJumpValues_of_index_two {ω : AddValuation L (WithTop ℝ)}
    {step : ℝ} (hstep : 0 < step) (hL : realValueSet ω = valueLattice step)
    (hE : quadraticBaseValueSet (E := E) ω = valueLattice (2 * step))
    (hinv : ∀ z, ω (σ z) = ω z) {t : L} (ht : t + σ t = 1)
    (hmax : ∀ y : L, y + σ y = 1 → ω y ≤ ω t)
    (hm : ω t = (mu E L ω : WithTop ℝ)) :
    adjustedDoubleJumpValues (E := E) ω = Set.range (fun n : ℤ => (2 * n + 1) * step) := by
  let a : ℝ := (2 * step)⁻¹
  have ha : 0 < a := inv_pos.mpr (mul_pos (by norm_num) hstep)
  have hastep : a * (2 * step) = 1 := inv_mul_cancel₀ (ne_of_gt (mul_pos (by norm_num) hstep))
  let scaled := rescaleValuation ω a ha
  have hram : IsRamifiedQuadraticValuation E L scaled := by
    constructor
    · intro z
      change scaleTop a (ω (σ z)) = scaleTop a (ω z)
      rw [hinv]
    · intro x hx
      obtain ⟨r, hr⟩ := exists_omega_eq_coe ω ((map_ne_zero (algebraMap E L)).mpr hx)
      have hmem : r ∈ quadraticBaseValueSet (E := E) ω := ⟨x, hr⟩
      rw [hE] at hmem
      obtain ⟨n, rfl⟩ := hmem
      refine ⟨n, ?_⟩
      change scaleTop a (ω (algebraMap E L x)) = _
      rw [hr, scaleTop_coe, WithTop.coe_eq_coe, mul_left_comm, hastep, mul_one]
    · have hmem : step ∈ realValueSet ω := by rw [hL]; exact ⟨1, by simp⟩
      obtain ⟨x, hx⟩ := hmem
      refine ⟨x, ?_⟩
      change scaleTop a (ω x) = _
      rw [hx, scaleTop_coe, WithTop.coe_eq_coe]
      linarith [show a * (2 * step) = 2 * (a * step) by ring]
  have hmu_scaled : mu E L scaled = a * mu E L ω := by
    refine mu_eq_of_traceOne_max ht ?_ ?_
    · change scaleTop a (ω t) = _
      rw [hm, scaleTop_coe]
    · intro y hy
      exact (scaleTop_strictMono ha).monotone (hmax y hy)
  have hodd (n : ℤ) : a * ((2 * (n : ℝ) + 1) * step) = n + 1 / 2 := by
    calc
      _ = ((n : ℝ) + 1 / 2) * (a * (2 * step)) := by ring
      _ = _ := by rw [hastep, mul_one]
  ext r
  change (r + mu E L ω ∈ Parameters.centralJumpValues (c := ι) ω) ↔ _
  rw [Parameters.mem_centralJumpValues_iff_traceZero]
  constructor
  · rintro ⟨y, hy, hy', hyr⟩
    obtain ⟨n, hn⟩ := hram.traceZero_parity hy hy'
    change scaleTop a (ω y) = _ at hn
    rw [hyr, scaleTop_coe, WithTop.coe_eq_coe, hmu_scaled, mul_add] at hn
    refine ⟨n, mul_left_cancel₀ (ne_of_gt ha) ?_⟩
    change a * ((2 * (n : ℝ) + 1) * step) = a * r
    rw [hodd]
    exact (add_right_cancel hn).symm
  · rintro ⟨n, rfl⟩
    obtain ⟨y, hy, hval⟩ := hram.exists_traceZero_omega_eq n
    have hy0 : y ≠ 0 := scaled.ne_top_iff.mp (hval.trans_ne WithTop.coe_ne_top)
    refine ⟨y, hy0, hy, (scaleTop_strictMono ha).injective ?_⟩
    change scaled y = scaleTop a _
    rw [hval, scaleTop_coe, WithTop.coe_eq_coe, hmu_scaled, mul_add]
    change (n : ℝ) + 1 / 2 + a * mu E L ω =
      a * ((2 * (n : ℝ) + 1) * step) + a * mu E L ω
    rw [hodd]

/-- The trace-one correction yields all three jump sets in Fact 6.5.1 for type R2. -/
theorem quadraticChevalleyJumps : QuadraticChevalleyJumpsStatement.{u, v} := by
  intro E L _ _ _ _ _ ω step e hstep he hinv hL hE
  obtain ⟨t, ht, hmax, hmu⟩ := exists_traceOne_max_of_valueLattice (E := E) ω hstep hinv hL
  have hm : mu E L ω ∈ valueLattice step := by
    rw [← hL]
    exact ⟨t, hmu⟩
  have hquot : adjustedQuotientJumpValues (E := E) ω = valueLattice step := by
    ext r
    change (r + mu E L ω / 2 ∈ Parameters.quotientJumpValues (c := fieldInvolution E L) ω) ↔ _
    rw [Parameters.mem_quotientJumpValues_iff ω hinv ht hmax, hmu, halfTop_coe, ← hL]
    constructor
    · rintro ⟨x, hx, hval⟩
      obtain ⟨s, hs⟩ := exists_omega_eq_coe ω hx
      rw [hs, ← WithTop.coe_add, WithTop.coe_eq_coe] at hval
      exact ⟨x, by rw [hs, add_right_cancel hval]⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, ω.ne_top_iff.mp (hx.trans_ne WithTop.coe_ne_top), by rw [hx, WithTop.coe_add]⟩
  have hdouble : adjustedDoubleJumpValues (E := E) ω =
      if e = 1 then valueLattice step else Set.range (fun n : ℤ => (2 * n + 1) * step) := by
    rcases he with rfl | rfl
    · simp only [Nat.cast_one, one_mul] at hE
      rw [ite_eq_left rfl]
      ext r
      change (r + mu E L ω ∈ Parameters.centralJumpValues (c := fieldInvolution E L) ω) ↔ _
      rw [centralJumpValues_of_equal_lattices hL hE, translate_valueLattice_iff hm]
    · simp only [Nat.cast_ofNat] at hE
      rw [ite_eq_right (by decide : (2 : ℕ) ≠ 1)]
      exact adjustedDoubleJumpValues_of_index_two hstep hL hE hinv ht hmax hmu
  refine ⟨?_, hquot, hdouble⟩
  have hfull_of_quot {r : ℝ} (hr : r ∈ adjustedQuotientJumpValues (E := E) ω) :
      r ∈ adjustedMultipliableJumpValues (E := E) ω := by
    change r + mu E L ω / 2 ∈ Parameters.quotientJumpValues (c := fieldInvolution E L) ω at hr
    obtain ⟨x, -, hx⟩ := (Parameters.mem_quotientJumpValues_iff ω hinv ht hmax _).mp hr
    exact ⟨Parameters.liftOfTraceOne ht x, (Parameters.depthA_liftOfTraceOne ω hinv ht x).trans hx⟩
  have hfull_of_double {r : ℝ} (hr : r ∈ adjustedDoubleJumpValues (E := E) ω) :
      r / 2 ∈ adjustedMultipliableJumpValues (E := E) ω := by
    obtain ⟨z, -, hz⟩ := (Parameters.mem_centralJumpValues_iff ω _).mp hr
    refine ⟨z.val, ?_⟩
    change halfTop (ω z.val.second) = _
    change ω z.val.second = _ at hz
    rw [hz, halfTop_coe, WithTop.coe_eq_coe]
    ring
  ext r
  constructor
  · rintro ⟨p, hp⟩
    change halfTop (ω p.second) = _ at hp
    have hp0 : p.second ≠ 0 := by
      intro h
      rw [h, ω.map_zero] at hp
      exact WithTop.top_ne_coe hp
    obtain ⟨s, hs⟩ := exists_omega_eq_coe ω hp0
    have hmem : s ∈ realValueSet ω := ⟨p.second, hs⟩
    rw [hL] at hmem
    obtain ⟨n, hn⟩ := hmem
    obtain ⟨m, hmn⟩ := hm
    rw [hs, halfTop_coe, WithTop.coe_eq_coe, ← hn, ← hmn] at hp
    exact ⟨n - m, by push_cast; linear_combination hp⟩
  · rintro ⟨n, rfl⟩
    rcases he with rfl | rfl
    · convert hfull_of_double (r := (n : ℝ) * step) ?_ using 1
      · ring
      · rw [hdouble, ite_eq_left rfl]
        exact ⟨n, rfl⟩
    · rcases Int.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
      · rw [hm]
        convert hfull_of_quot (r := (m : ℝ) * step) ?_ using 1
        · push_cast
          ring
        · rw [hquot]
          exact ⟨m, rfl⟩
      · have hm' : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
        change (n : ℝ) * (step / 2) ∈ adjustedMultipliableJumpValues (E := E) ω
        rw [hm']
        convert hfull_of_double (r := (2 * (m : ℝ) + 1) * step) ?_ using 1
        · ring
        · rw [hdouble, ite_eq_right (by decide : (2 : ℕ) ≠ 1)]
          exact ⟨m, rfl⟩

end Langlands.Geometry.Building
