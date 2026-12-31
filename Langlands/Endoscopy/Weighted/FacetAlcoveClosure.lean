import Langlands.Endoscopy.Weighted.FacetHeckeFormula
import Mathlib.Tactic.Module

/-! # The full alcove fixer fixes every incident position -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Filter
open scoped CategoryTheory.MonObj _root_.Topology

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v p : ToralPoint D ℚ}

/-- Every point strictly past the initial endpoint on the segment from an
incident position to a regular position lies in the same alcove. -/
theorem Transport.InClosure.towards (hc : t.InClosure v p) (hv : t.Position v)
    (hp : t.Regular p) {s : ℚ} (hs : 0 < s) (hs' : s ≤ 1) :
    t.Position ((1 - s) • v + s • p) ∧ t.SameAlcove p ((1 - s) • v + s • p) := by
  constructor
  · intro τ a
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linear_combination (1 - s) * hv τ a + s * hp.1 τ a
  · rintro H hH ⟨z, ⟨a, b, ha, hb, hab, rfl⟩, hz⟩
    have hpos : 0 < a + b * s := by
      rcases eq_or_lt_of_le hb with h|h
      · rw [← h] at hab ⊢
        linarith
      · exact add_pos_of_nonneg_of_pos ha (mul_pos h hs)
    have he := hc H hH (a • p + b • ((1 - s) • v + s • p))
      ⟨b * (1 - s), a + b * s, mul_nonneg hb (sub_nonneg.mpr hs'),
      hpos.le, by linarith, by module⟩ hz
    have he' : (a + b * s) • (p - v) = 0 := by
      calc
        _ = a • p + b • ((1 - s) • v + s • p) - (a + b) • v := by module
        _ = 0 := by rw [he, hab, one_smul, sub_self]
    have hpv := sub_eq_zero.mp ((smul_eq_zero.mp he').resolve_left hpos.ne')
    rw [he, ← hpv] at hz
    exact hp.2 H hH hz

namespace Chart

private theorem bound_of_lt {d : ℚ} {x : WithTop ℝ}
    (h : ∀ q : ℚ, q < d → ((q : ℝ) : WithTop ℝ) ≤ x) :
    ((d : ℝ) : WithTop ℝ) ≤ x := by
  induction x using WithTop.recTopCoe with
  | top => exact le_top
  | coe x =>
    simp only [WithTop.coe_le_coe] at h ⊢
    by_contra! hx
    obtain ⟨q, hxq, hqd⟩ := exists_rat_btwn hx
    exact hxq.not_ge (h q (by exact_mod_cast hqd))

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  (C : Chart R P)

private theorem splitBound_limit {X : Additive (lieKernel C.G (SeparableClosure F))}
    {d : ℚ} (h : ∀ q < d, C.splitBound v q X) : C.splitBound v d X := by
  refine ⟨fun χ => bound_of_lt fun q hq => (h q hq).1 χ, fun a => bound_of_lt fun q hq => ?_⟩
  unfold rootDepth at hq
  have h' := (h (q + v (D.datum.root a)) (lt_sub_iff_add_lt.mp hq)).2 a
  simpa only [rootDepth, add_sub_cancel_right] using h'

private theorem splitBound_between {w : ToralPoint D ℚ} {d e : ℚ} (hle : e ≤ d)
    (h : ∀ a : R, rootDepth w e a ≤ rootDepth v d a)
    {X : Additive (lieKernel C.G (SeparableClosure F))} (hX : C.splitBound v d X) :
    C.splitBound w e X := by
  exact ⟨fun χ => (WithTop.coe_le_coe.mpr (Rat.cast_le.mpr hle)).trans (hX.1 χ),
    fun a => (WithTop.coe_le_coe.mpr (Rat.cast_le.mpr (h a))).trans (hX.2 a)⟩

/-- A pointwise alcove fixer is contained in the full fixer of every
position in the closure of the alcove. -/
theorem alcoveFixer_le_fixer (hv : t.Position v) (hp : t.Regular p) (hc : t.InClosure v p) :
    C.alcoveFixer t p ≤ C.fixer v := by
  intro g hg
  have hfix (s : ℚ) (hs : 0 < s) (hs' : s ≤ 1) : C.Fixes ((1 - s) • v + s • p) g :=
    (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hg _) (hc.towards hv hp hs hs'))
  refine ⟨(hfix 1 one_pos le_rfl).1, fun d X => ?_⟩
  have hstep (q : ℚ) (hq : q < d) :
      (C.splitBound v d (C.geometricAdjoint g X) → C.splitBound v q X) ∧
      (C.splitBound v d X → C.splitBound v q (C.geometricAdjoint g X)) := by
    obtain ⟨e, hqe, hed⟩ := exists_between hq
    have hev : ∀ᶠ s : ℚ in 𝓝 0, ∀ a : R,
        rootDepth v q a ≤ rootDepth ((1 - s) • v + s • p) e a ∧
        rootDepth ((1 - s) • v + s • p) e a ≤ rootDepth v d a := by
      apply eventually_all.mpr
      intro a
      have hlim : Tendsto (fun s : ℚ => rootDepth ((1 - s) • v + s • p) e a)
          (𝓝 0) (𝓝 (rootDepth v e a)) := by
        simp only [rootDepth, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        simpa using (show Continuous (fun s : ℚ => e -
          ((1 - s) * v (D.datum.root a) + s * p (D.datum.root a))) by fun_prop).tendsto 0
      exact ((hlim.eventually_const_lt (show rootDepth v q a < rootDepth v e a by unfold rootDepth; linarith)).and
        (hlim.eventually_lt_const (show rootDepth v e a < rootDepth v d a by unfold rootDepth; linarith))).mono fun _ h =>
          ⟨h.1.le, h.2.le⟩
    have hs : ∀ᶠ s : ℚ in 𝓝[>] 0, 0 < s ∧ s < 1 ∧ ∀ a : R,
        rootDepth v q a ≤ rootDepth ((1 - s) • v + s • p) e a ∧
        rootDepth ((1 - s) • v + s • p) e a ≤ rootDepth v d a :=
      eventually_mem_nhdsWithin.and (((gt_mem_nhds one_pos : ∀ᶠ s : ℚ in 𝓝 0, s < 1).and
        hev).filter_mono nhdsWithin_le_nhds)
    obtain ⟨s, hs, hs', ha⟩ := hs.exists
    have hf := ((C.fixes_iff _ g).mp (hfix s hs hs'.le)).2 e X
    exact ⟨fun hx => C.splitBound_between hqe.le (fun a => (ha a).1)
      (hf.mp (C.splitBound_between hed.le (fun a => (ha a).2) hx)),
      fun hx => C.splitBound_between hqe.le (fun a => (ha a).1)
      (hf.mpr (C.splitBound_between hed.le (fun a => (ha a).2) hx))⟩
  exact ⟨fun hx => C.splitBound_limit fun q hq => (hstep q hq).1 hx,
    fun hx => C.splitBound_limit fun q hq => (hstep q hq).2 hx⟩

end Chart
end Langlands.Endoscopy.Weighted.Facet
