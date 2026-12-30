import Langlands.Endoscopy.Weighted.FacetHeckeFormula
import Langlands.Endoscopy.Weighted.FacetQuotients
import Langlands.Endoscopy.Weighted.FacetWallSeparation
import Langlands.Endoscopy.Weighted.FacetGaloisBound

/-! # Local discreteness of walls and rigidity of the pointwise fixer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Filter _root_.Topology
open scoped CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 120000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {c v w : ToralPoint D ℚ}

/-- All root levels on the grid of denominator `e`, including levels that
need not occur as walls of the transport. -/
def Transport.rootLevelGrid (t : Transport R k) (e : ℕ) : Set (Set (ToralPoint D ℚ)) :=
  {H | ∃ (a : R) (z : ℚ), H = t.rootLevel a z ∧ OnGrid e z}

theorem grid_near {e : ℕ} (he : 0 < e) (a b : ℚ) :
    ∀ᶠ s in 𝓝 (0 : ℚ), OnGrid e (a + s * b) → a + s * b = a := by
  have h : Tendsto (fun s : ℚ => (a + s * b) * e) (𝓝 0) (𝓝 (a * e)) := by
    simpa using (show Continuous (fun s : ℚ => (a + s * b) * e) by fun_prop).tendsto 0
  filter_upwards [h.eventually_lt_const (Int.lt_floor_add_one _),
    h.eventually_const_lt (sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _))] with s hu hl
  rintro ⟨m, hm⟩
  change (a + s * b) * e < _ at hu
  change _ < (a + s * b) * e at hl
  rw [hm] at hu hl
  have hu' : m < ⌊a * e⌋ + 1 := by exact_mod_cast hu
  have hl' : ⌈a * e⌉ - 1 < m := by exact_mod_cast hl
  apply mul_right_cancel₀ (show (e : ℚ) ≠ 0 by positivity)
  rw [hm]
  exact le_antisymm (Int.le_floor.mp (by omega)) (Int.ceil_le.mp (by omega))

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {g : rationalPoints C.G}

namespace Chart

/-- Every wall level belongs to one discrete grid, uniformly in the position. -/
theorem Realizes.wall_grid (hc : C.Realizes t) :
    ∃ e : ℕ, 0 < e ∧ ∀ H, t.IsWall H → H ∈ t.rootLevelGrid e := by
  let f := hc.coordinates
  obtain ⟨e, he, -, -, -, hg⟩ := denominatorStatement hc f
  refine ⟨e, he, ?_⟩
  rintro H ⟨a, z, rfl, ⟨p, ⟨hp, hpa⟩, Z, hZ, hne⟩, -⟩
  rw [← hc.leading_range 0 hp f] at hZ
  obtain ⟨X, rfl⟩ := hZ
  let x : P.graded.piece (rootDepth p 0 a) := ⟨(f.coords X.val).2 a, X.property.2 a⟩
  have hx : P.graded.reduce _ x ≠ 0 := hne
  have hval : P.graded.val ((f.coords X.val).2 a) = (rootDepth p 0 a : WithTop ℚ) :=
    le_antisymm (not_lt.mp fun h => hx ((P.graded.ker_reduce _ x).mpr h))
      ((P.graded.mem_piece _ x.val).mp x.property)
  obtain ⟨m, hm⟩ := hg X.val a _ hval
  rw [rootDepth, hpa, zero_sub, neg_mul] at hm
  exact ⟨a, z, rfl, -m, by rw [Int.cast_neg, ← hm, neg_neg]⟩

/-- Small positive steps from a regular position towards any other position
stay in the same alcove. -/
theorem Realizes.small_segment (hC : C.Realizes t) (hc : t.Regular c) (hv : t.Position v) :
    ∃ s : ℚ, 0 < s ∧ s ≤ 1 ∧ t.Position (c + s • (v - c)) ∧
      t.SameAlcove c (c + s • (v - c)) := by
  obtain ⟨e, he, hg⟩ := hC.wall_grid
  have h : ∀ᶠ s in 𝓝 (0 : ℚ), ∀ a : R,
      OnGrid e ((c + s • (v - c)) (D.datum.root a)) →
        (c + s • (v - c)) (D.datum.root a) = c (D.datum.root a) := by
    apply eventually_all.mpr
    intro a
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] using
      grid_near he (c (D.datum.root a)) ((v - c) (D.datum.root a))
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨s, hs, hs'⟩ := exists_between (lt_min hu zero_lt_one)
  refine ⟨s, hs, (lt_min_iff.mp hs').2.le, ?_, ?_⟩
  · intro τ a
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    rw [show v (D.datum.root (t.index τ a)) - c (D.datum.root (t.index τ a)) =
      v (D.datum.root a) - c (D.datum.root a) by linarith [hc.1 τ a, hv τ a]]
    linarith [hc.1 τ a]
  · rintro H hH ⟨z, hz, hzH⟩
    obtain ⟨a, q, rfl, hq⟩ := hg H hH
    rw [segment_eq_image'] at hz
    obtain ⟨b, ⟨hb, hb'⟩, rfl⟩ := hz
    dsimp only at hzH
    rw [add_sub_cancel_left, smul_smul] at hzH
    have hb'' : b * s ∈ Set.Ioo l u := ⟨hl.trans_le (mul_nonneg hb hs.le),
      (mul_le_of_le_one_left hs.le hb').trans_lt (lt_min_iff.mp hs').1⟩
    have hq' : OnGrid e ((c + (b * s) • (v - c)) (D.datum.root a)) := by
      rw [hzH.2]
      exact hq
    have heq := hsub hb'' a hq'
    exact hc.2 _ hH ⟨hc.1, heq.symm.trans hzH.2⟩

/-- Membership in the full pointwise fixer, expressed by the filtration tests. -/
theorem mem_alcoveFixer_iff : g ∈ C.alcoveFixer t c ↔
    ∀ p, t.Position p → t.SameAlcove c p → C.Fixes p g := by
  simp only [alcoveFixer, Subgroup.mem_iInf, mem_fixer, and_imp]

private theorem bound_step {a b s : ℚ} (hs : 0 ≤ s) (hs' : s ≤ 1) {r : WithTop ℝ}
    (ha : ((a : ℝ) : WithTop ℝ) ≤ r) (hb : ((b : ℝ) : WithTop ℝ) ≤ r) :
    (((a + s * (b - a) : ℚ) : ℝ) : WithTop ℝ) ≤ r := by
  rcases le_total a b with h | h
  · apply le_trans _ hb
    rw [WithTop.coe_le_coe, Rat.cast_le]
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr h) hs']
  · apply le_trans _ ha
    rw [WithTop.coe_le_coe, Rat.cast_le]
    linarith [mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr h)]

/-- A vector lying in two geometric filtration steps lies in each interpolated step. -/
theorem splitBound_step {d d' s : ℚ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    {X : Additive (lieKernel C.G (SeparableClosure F))}
    (hv : C.splitBound v d X) (hw : C.splitBound w d' X) :
    C.splitBound (v + s • (w - v)) (d + s * (d' - d)) X := by
  refine ⟨fun χ => bound_step hs hs' (hv.1 χ) (hw.1 χ), fun a => ?_⟩
  rw [show rootDepth (v + s • (w - v)) (d + s * (d' - d)) a =
      rootDepth v d a + s * (rootDepth w d' a - rootDepth v d a) by
    simp only [rootDepth, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      smul_eq_mul]
    ring]
  exact bound_step hs hs' (hv.2 a) (hw.2 a)

private theorem root_le_of_carries (hC : C.Realizes t) (hc : t.Regular c)
    (hw : t.Position w) (hg : g ∈ C.alcoveFixer t c) (h : C.Carries v w g) (a : R) :
    v (D.datum.root a) ≤ w (D.datum.root a) := by
  obtain ⟨s, hs, hs', hp, ha⟩ := hC.small_segment hc hw
  have hfix := mem_alcoveFixer_iff.mp hg
  have h₀ := ((hfix c hc.1 hc.sameAlcove).2 _ _).mpr
    ((C.splitBound_root_iff c _ a).mpr le_rfl)
  have h₁ := (h.bounds _ _).mpr ((C.splitBound_root_iff v _ a).mpr le_rfl)
  have h₂ := ((hfix _ hp ha).2 _ _).mp (splitBound_step hs.le hs' h₀ h₁)
  rw [splitBound_root_iff, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    smul_eq_mul] at h₂
  apply (mul_le_mul_iff_right₀ hs).mp
  linarith

/-- The pointwise fixer of an alcove cannot transport one position to another
with a different value at any root. The same transport is realized by the identity. -/
theorem Carries.one_of_mem_alcoveFixer (h : C.Carries v w g) (hC : C.Realizes t)
    (hc : t.Regular c) (hv : t.Position v) (hw : t.Position w)
    (hg : g ∈ C.alcoveFixer t c) : C.Carries v w 1 := by
  constructor
  · intro χ
    rw [← h.height, valuationHeight_one, (mem_alcoveFixer_iff.mp hg c hc.1 hc.sameAlcove).1]
  · have he : ∀ a : R, w (D.datum.root a) = v (D.datum.root a) := fun a =>
      le_antisymm (root_le_of_carries hC hc hv ((C.alcoveFixer t c).inv_mem hg) h.symm a)
        (root_le_of_carries hC hc hw hg h a)
    intro d X
    simpa using (C.splitBound_eq_iff.mpr he d X)

end Chart
end Langlands.Endoscopy.Weighted.Facet
