import Langlands.Endoscopy.Weighted.FacetFixed

/-! # Small prime-integral changes of position and depth -/

namespace Langlands.Endoscopy.Weighted.Facet

open Filter _root_.Topology Nonstandard

universe i x y r

/-- Positive parameters integral at `p` occur in every neighborhood of zero. -/
theorem exists_pos_primeDen {p : ℕ} (hp : p.Prime) {P : ℚ → Prop}
    (h : ∀ᶠ δ in 𝓝 (0 : ℚ), P δ) : ∃ δ : ℚ, 0 < δ ∧ ¬ p ∣ δ.den ∧ P δ := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hpn : ¬ p ∣ p * n + 1 := by
    rw [Nat.dvd_add_right (dvd_mul_right p n)]
    exact hp.not_dvd_one
  have hpos : 0 < ((↑(p * n + 1) : ℚ)⁻¹) := by positivity
  refine ⟨_, hpos, primeDen_inv_nat hpn, hball ?_⟩
  rw [Rat.dist_eq, Rat.cast_zero, sub_zero, abs_of_pos (by exact_mod_cast hpos),
    Rat.cast_inv, Rat.cast_natCast, ← one_div, Nat.cast_add, Nat.cast_one]
  exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (by exact_mod_cast Nat.le_mul_of_pos_left n hp.pos) _)) hn

private theorem cutClosure_near {e : ℕ} (he : 0 < e) (x c : ℚ) :
    ∀ᶠ δ in 𝓝 (0 : ℚ), CutClosure e (x + δ * c) x := by
  have h : Tendsto (fun δ : ℚ => (x + δ * c) * e) (𝓝 0) (𝓝 (x * e)) := by
    simpa using (show Continuous (fun δ : ℚ => (x + δ * c) * e) by fun_prop).tendsto 0
  have he' : 0 < (e : ℚ) := by exact_mod_cast he
  filter_upwards [h.eventually_lt_const (Int.lt_floor_add_one _),
    h.eventually_const_lt (sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _))] with δ hu hl
  rintro z ⟨m, hm⟩
  constructor <;> intro hm' <;> apply (mul_le_mul_iff_left₀ he').mp <;>
    replace hm' := (mul_le_mul_iff_left₀ he').mpr hm' <;> rw [hm] at hm' ⊢
  · apply Int.le_floor.mp
    have hlt : m < ⌊x * e⌋ + 1 := by exact_mod_cast hm'.trans_lt hu
    omega
  · apply Int.ceil_le.mp
    have hlt : ⌈x * e⌉ - 1 < m := by exact_mod_cast hl.trans_le hm'
    omega

/-- At sufficiently small positive prime-integral times the old point is in
    the closure of the cell through the translated point. -/
theorem nearbyStep : NearbyStepStatement.{i,x,y,r} := by
  intro D R k _ _ t e he v d hv μ hμ ε hε
  have hc : ∀ᶠ δ in 𝓝 (0 : ℚ),
      CellClosure (cuts R) e (step v μ δ, d + 2 * δ) (v,d) := by
    unfold CellClosure
    apply eventually_all.mpr
    rintro (_ | a)
    · simpa only [cuts_none, mul_comm (2 : ℚ)] using cutClosure_near he d 2
    · change ∀ᶠ δ in 𝓝 (0 : ℚ), CutClosure e (rootDepth (step v μ δ) (d + 2 * δ) a)
        (rootDepth v d a)
      simp_rw [rootDepth_step]
      exact cutClosure_near he _ _
  obtain ⟨δ, hδ, hp, hlt, hclose⟩ := exists_pos_primeDen (CharP.prime_ringChar k)
    ((gt_mem_nhds hε : ∀ᶠ δ in 𝓝 (0 : ℚ), δ < ε).and hc)
  exact ⟨δ, hδ, hlt, hp, hv.step hμ hp, hclose⟩

end Langlands.Endoscopy.Weighted.Facet
