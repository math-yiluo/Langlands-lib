import Langlands.Endoscopy.Weighted.FacetIwahoriHecke
import Langlands.Endoscopy.Weighted.FacetQuotients

/-! # Segments and separating walls of a rational apartment -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard

universe i x y r u
variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v w z : ToralPoint D ℚ}

namespace Transport

theorem Position.segment (hv : t.Position v) (hw : t.Position w) (hz : z ∈ segment ℚ v w) :
    t.Position z := by
  obtain ⟨a, b, -, -, hab, rfl⟩ := hz
  intro τ j
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  linear_combination a * hv τ j + b * hw τ j - t.shift τ j * hab

theorem segment_inter_rootLevel_iff (hv : t.Position v) (hw : t.Position w) (a : R) (c : ℚ) :
    (segment ℚ v w ∩ t.rootLevel a c).Nonempty ↔
      (v (D.datum.root a) ≤ c ∧ c ≤ w (D.datum.root a)) ∨
      (w (D.datum.root a) ≤ c ∧ c ≤ v (D.datum.root a)) := by
  rw [← Set.mem_uIcc, ← segment_eq_uIcc]
  constructor
  · rintro ⟨_, ⟨s, u, hs, hu, hsu, rfl⟩, _, rfl⟩
    exact ⟨s, u, hs, hu, hsu, rfl⟩
  · rintro ⟨s, u, hs, hu, hsu, rfl⟩
    have h : s • v + u • w ∈ segment ℚ v w := ⟨s, u, hs, hu, hsu, rfl⟩
    exact ⟨_, h, hv.segment hw h, rfl⟩

theorem separates_rootLevel_iff (hv : t.Position v) (hw : t.Position w) (a : R) (c : ℚ) :
    Separates (t.rootLevel a c) v w ↔
      (v (D.datum.root a) < c ∧ c < w (D.datum.root a)) ∨
      (w (D.datum.root a) < c ∧ c < v (D.datum.root a)) := by
  rw [Separates, segment_inter_rootLevel_iff hv hw]
  simp only [rootLevel, Set.mem_ofPred, hv, hw, true_and]
  grind

theorem sameAlcove_iff (hv : t.Position v) (hw : t.Position w) :
    t.SameAlcove v w ↔ ∀ (a : R) (c : ℚ), t.IsWall (t.rootLevel a c) →
      (v (D.datum.root a) < c ∧ w (D.datum.root a) < c) ∨
      (c < v (D.datum.root a) ∧ c < w (D.datum.root a)) := by
  constructor
  · intro h a c hH
    have h' := h _ hH
    rw [segment_inter_rootLevel_iff hv hw] at h'
    grind
  · rintro h _ ⟨a, c, rfl, h₁, h₂⟩
    have := h a c ⟨a, c, rfl, h₁, h₂⟩
    rw [segment_inter_rootLevel_iff hv hw]
    grind

theorem SameAlcove.symm (h : t.SameAlcove v w) : t.SameAlcove w v := by
  intro H hH
  rw [segment_symm]
  exact h H hH

theorem Regular.sameAlcove (h : t.Regular v) : t.SameAlcove v v := by
  intro H hH
  simpa only [segment_same, Set.singleton_inter_nonempty] using h.2 H hH

theorem SameAlcove.regular (h : t.SameAlcove v w) (hw : t.Position w) : t.Regular w :=
  ⟨hw, fun H hH hwH => h H hH ⟨w, right_mem_segment ℚ v w, hwH⟩⟩

theorem SameAlcove.trans (h : t.SameAlcove v w) (h' : t.SameAlcove w z)
    (hv : t.Position v) (hw : t.Position w) (hz : t.Position z) : t.SameAlcove v z := by
  rw [sameAlcove_iff hv hw] at h
  rw [sameAlcove_iff hw hz] at h'
  rw [sameAlcove_iff hv hz]
  intro a c hH
  specialize h a c hH
  specialize h' a c hH
  grind

end Transport

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P}

namespace Chart.Realizes

theorem occurs_onGrid (hc : C.Realizes t) {f : C.Coordinates} {e : ℕ} (hg : f.Gridded e)
    (hv : t.Position v) {d : ℚ} {a : R} (ha : t.Occurs v d a) : OnGrid e (rootDepth v d a) := by
  obtain ⟨x, hx, hne⟩ := ha
  rw [← hc.leading_range d hv f] at hx
  obtain ⟨X, rfl⟩ := hx
  refine hg.2 X.val a _ ?_
  refine le_antisymm (le_of_not_gt fun h => hne ?_) ((P.graded.mem_piece _ _).mp (X.property.2 a))
  exact (P.graded.ker_reduce _ _).mpr h

end Chart.Realizes

theorem OnGrid.finite_Icc {e : ℕ} (he : 0 < e) (a b : ℚ) :
    {x | OnGrid e x ∧ x ∈ Set.Icc a b}.Finite := by
  have he' : (0 : ℚ) < e := by positivity
  refine ((Set.finite_Icc ⌈a * e⌉ ⌊b * e⌋).image (fun n : ℤ => (n : ℚ) / e)).subset ?_
  rintro x ⟨⟨n, hn⟩, h₁, h₂⟩
  refine ⟨n, ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩, (div_eq_iff he'.ne').mpr hn.symm⟩
  · rw [← hn]; exact mul_le_mul_of_nonneg_right h₁ he'.le
  · rw [← hn]; exact mul_le_mul_of_nonneg_right h₂ he'.le

namespace Chart.Realizes

/-- Only finitely many walls meet the segment, even when an endpoint lies on a wall. -/
theorem finite_walls_segment (hc : C.Realizes t) (hv : t.Position v) (hw : t.Position w) :
    {H | t.IsWall H ∧ (segment ℚ v w ∩ H).Nonempty}.Finite := by
  obtain ⟨e, he, -, -, hg, -⟩ := hc.common_grid hc hc.coordinates hc.coordinates
  have fin (a : R) := (OnGrid.finite_Icc he (min (v (D.datum.root a)) (w (D.datum.root a)))
    (max (v (D.datum.root a)) (w (D.datum.root a)))).image (t.rootLevel a)
  refine (Set.finite_iUnion fin).subset ?_
  rintro H ⟨⟨a, c, rfl, ⟨z, ⟨hz, hz'⟩, ha⟩, -⟩, hs⟩
  have hgrid := hc.occurs_onGrid hg hz ha
  rw [rootDepth, zero_sub, hz'] at hgrid
  have hg' : OnGrid e c := by
    obtain ⟨n, hn⟩ := hgrid
    exact ⟨-n, by rw [Int.cast_neg, ← hn, neg_mul, neg_neg]⟩
  exact Set.mem_iUnion.mpr ⟨a, c, ⟨hg', Set.mem_uIcc.mpr
    ((Transport.segment_inter_rootLevel_iff hv hw a c).mp hs)⟩, rfl⟩

theorem finite_separating_walls (hc : C.Realizes t) (hv : t.Position v) (hw : t.Position w) :
    {H | t.IsWall H ∧ Separates H v w}.Finite :=
  (hc.finite_walls_segment hv hw).subset fun _ h => ⟨h.1, h.2.2.2⟩

end Chart.Realizes
end Langlands.Endoscopy.Weighted.Facet
