import Langlands.Endoscopy.Weighted.FacetWallSeparation
import Langlands.Endoscopy.Weighted.FacetFixerSteps

/-! # Induction along one segment by strict grid crossings -/

namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard

universe i x y
variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {e : ℕ}
  {p v w q : ToralPoint D ℚ}

theorem Iwahori.mem_openSegment_before (p q : ToralPoint D ℚ) {r : ℚ} (hr : 0 < r) :
    p ∈ openSegment ℚ (p + r • (p - q)) q := by
  have h : 0 < 1 + r := by positivity
  refine ⟨1 / (1 + r), r / (1 + r), by positivity, by positivity, ?_, ?_⟩
  · rw [← add_div, div_self h.ne']
  · ext χ
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    field_simp
    <;> ring

/-- Keep track of a point preceding the start of a subdivided segment. -/
theorem Iwahori.split_openSegment (hv : v ∈ openSegment ℚ p q)
    (hw : w ∈ openSegment ℚ v q) : v ∈ openSegment ℚ p w ∧ w ∈ openSegment ℚ p q := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hv
  obtain ⟨c, d, hc, hd, hcd, rfl⟩ := hw
  have he : 0 < c * b + d := by positivity
  constructor
  · refine ⟨a * d / (c * b + d), b / (c * b + d), by positivity, by positivity, ?_, ?_⟩
    · rw [← add_div, div_eq_iff he.ne']
      linear_combination d * hab - b * hcd
    · ext χ
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      field_simp
      <;> ring
  · refine ⟨c * a, c * b + d, by positivity, he, ?_, ?_⟩
    · linear_combination c * hab + hcd
    · ext χ
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      ring

namespace NoCrossing

private def weight : Option R → D.X
  | none => 0
  | some a => D.datum.root a

private theorem eval_weight (p : ToralPoint D ℚ) (a : Option R) :
    p (weight a) = coordShift p a := by
  cases a <;> simp [weight, coordShift]

private def crossings (R : Set D.I) (e : ℕ) (p q : ToralPoint D ℚ) :
    Set ((Option R × Option R) × ℚ) :=
  {j | OnGrid e j.2 ∧ p (weight j.1.1 - weight j.1.2) < j.2 ∧
    j.2 < q (weight j.1.1 - weight j.1.2)}

private theorem finite_crossings (R : Set D.I) (he : 0 < e) (p q : ToralPoint D ℚ) :
    (crossings R e p q).Finite := by
  have h (j : Option R × Option R) := (OnGrid.finite_Icc he
    (p (weight j.1 - weight j.2)) (q (weight j.1 - weight j.2))).image (Prod.mk j)
  refine (Set.finite_iUnion h).subset ?_
  rintro ⟨j, z⟩ ⟨hz, hp, hq⟩
  exact Set.mem_iUnion.mpr ⟨j, z, ⟨hz, hp.le, hq.le⟩, rfl⟩

private theorem find_crossing (h : ¬ NoCrossing R e p q) :
    ∃ j ∈ crossings R e p q, ∃ v ∈ openSegment ℚ p q, v (weight j.1.1 - weight j.1.2) = j.2 := by
  unfold NoCrossing at h
  push_neg at h
  obtain ⟨a, b, s, u, hs, hu, hp, hq⟩ := h
  let χ := weight a - weight b
  have hp' : p χ < u - s := by
    dsimp only [χ]
    rw [map_sub, eval_weight, eval_weight]
    linarith
  have hq' : u - s < q χ := by
    dsimp only [χ]
    rw [map_sub, eval_weight, eval_weight]
    linarith
  refine ⟨((a, b), u - s), ⟨hu.sub hs, hp', hq'⟩, ?_⟩
  have hh : u - s ∈ openSegment ℚ (p χ) (q χ) := Ioo_subset_openSegment ⟨hp', hq'⟩
  obtain ⟨a', b', ha', hb', hab, he⟩ := hh
  exact ⟨_, ⟨a', b', ha', hb', hab, rfl⟩, he⟩

private theorem crossings_strict {j : (Option R × Option R) × ℚ}
    (hj : j ∈ crossings R e p q) (hv : v ∈ openSegment ℚ p q)
    (he : v (weight j.1.1 - weight j.1.2) = j.2) :
    crossings R e p v ⊂ crossings R e p q ∧ crossings R e v q ⊂ crossings R e p q := by
  have h (χ : D.X) : (p χ ≤ v χ ∧ v χ ≤ q χ) ∨ (q χ ≤ v χ ∧ v χ ≤ p χ) := by
    rw [← Set.mem_uIcc, ← segment_eq_uIcc]
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hv
    exact ⟨a, b, ha.le, hb.le, hab, rfl⟩
  constructor
  · refine ⟨?_, fun h' => (h' hj).2.2.ne he.symm⟩
    rintro k ⟨hk, hp, hv'⟩
    refine ⟨hk, hp, ?_⟩
    rcases h (weight k.1.1 - weight k.1.2) with hh | hh
    · exact hv'.trans_le hh.2
    · exact ((hp.trans hv').not_ge hh.2).elim
  · refine ⟨?_, fun h' => (h' hj).2.1.ne he⟩
    rintro k ⟨hk, hv', hq⟩
    refine ⟨hk, ?_, hq⟩
    rcases h (weight k.1.1 - weight k.1.2) with hh | hh
    · exact hh.1.trans_lt hv'
    · exact ((hv'.trans hq).not_ge hh.1).elim

/-- A property of ordered pairs which holds on single grid steps and glues
over interior cuts holds on every rational segment. -/
theorem segment_induction (R : Set D.I) (he : 0 < e)
    (P : ToralPoint D ℚ → ToralPoint D ℚ → Prop)
    (step : ∀ p q, NoCrossing R e p q → P p q)
    (join : ∀ p v q, v ∈ openSegment ℚ p q → P p v → P v q → P p q)
    (p q : ToralPoint D ℚ) : P p q := by
  suffices ∀ n : ℕ, ∀ p q, (crossings R e p q).ncard = n → P p q from this _ p q rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p q hn
    by_cases h : NoCrossing R e p q
    · exact step p q h
    obtain ⟨j, hj, v, hv, heq⟩ := find_crossing h
    obtain ⟨hl, hr⟩ := crossings_strict hj hv heq
    have hf := finite_crossings R he p q
    exact join p v q hv (ih _ ((Set.ncard_lt_ncard hl hf).trans_eq hn) p v rfl)
      (ih _ ((Set.ncard_lt_ncard hr hf).trans_eq hn) v q rfl)

end NoCrossing
end Langlands.Endoscopy.Weighted.Facet
