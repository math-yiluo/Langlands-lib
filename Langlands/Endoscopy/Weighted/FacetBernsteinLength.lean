import Langlands.Endoscopy.Weighted.FacetHeckeLength
import Langlands.Endoscopy.Weighted.FacetHeckeMotion
import Langlands.Endoscopy.Weighted.FacetChartDirection

/-! # The spherical subgroup and lengths along a dominant chamber -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

variable {D : BasedDatum.{i,x,y}} {R q : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ c₀ : ToralPoint D ℚ}

/-- Linear parts chosen in the absolute Weyl group distinguish the elements
of the stabilizer, since the latter fix `v₀` and fix all nonpositions. -/
theorem Transport.finite_spherical (t : Transport R k) (h₀ : t.Position v₀) :
    Finite (t.Spherical v₀) := by
  have h (n : t.Spherical v₀) : ∃ w : leviWeyl D R, ∀ v, t.Position v →
      n.val.val v - v₀ = toralMotion w.val (v - v₀) := by
    obtain ⟨w, hw, he⟩ := Transport.iwahoriWeyl_linearPart n.val
    refine ⟨⟨w, hw.1⟩, fun v hv => ?_⟩
    have hs := he v v₀ hv h₀
    rw [n.property] at hs
    exact hs
  choose w hw using h
  apply Finite.of_injective w
  intro m n he
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro v
  by_cases hv : t.Position v
  · have heq := hw m v hv
    rw [he, ← hw n v hv] at heq
    exact sub_left_inj.mp heq
  · rw [Transport.iwahoriWeyl_fixed_outside m.val.property v hv,
      Transport.iwahoriWeyl_fixed_outside n.val.property v hv]

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P}

namespace Chart.Realizes

/-- Factor with the translation on the right, as needed for a left ideal. -/
theorem spherical_mul_translation (ht : C.Realizes t) (h₀ : t.Position v₀)
    (n : t.iwahoriWeyl v₀) : ∃ (w : t.Spherical v₀) (a : t.iwahoriWeyl v₀)
      (l : ToralPoint D ℚ), n = w.val * a ∧ t.IsTranslation a l := by
  obtain ⟨a, p, ha, hn, hp⟩ := ht.translation_mul_spherical h₀ n⁻¹
  have hp' : p.val.symm v₀ = v₀ := p.val.symm_apply_eq.mpr hp.symm
  refine ⟨⟨p⁻¹, hp'⟩, a⁻¹, -((n⁻¹).val v₀ - v₀), ?_, ?_⟩
  · change n = p⁻¹ * a⁻¹
    rw [← mul_inv_rev, ← hn, inv_inv]
  · intro v hv
    have h := ha _ (Transport.position_iwahoriWeyl a⁻¹ hv)
    change a.val (a.val.symm v) = a.val.symm v + _ at h
    rw [Equiv.apply_symm_apply] at h
    exact (eq_sub_iff_add_eq.mpr h.symm).trans (sub_eq_add_neg _ _)

/-- On each root the displacement of a dominant translation has the weak
sign prescribed by the base chamber. It vanishes on the minimal roots. -/
private theorem dominant_sign (ht : C.Realizes t) (h₀ : t.Position v₀)
    (hc : t.Adapted v₀ c₀ q) {a : t.iwahoriWeyl v₀} {l : ToralPoint D ℚ}
    (ha : t.IsTranslation a l) (hl : Dominant R v₀ c₀ l) (j : R) :
    (v₀ (D.datum.root j) ≤ c₀ (D.datum.root j) → 0 ≤ l (D.datum.root j)) ∧
    (c₀ (D.datum.root j) ≤ v₀ (D.datum.root j) → l (D.datum.root j) ≤ 0) := by
  rcases lt_trichotomy (v₀ (D.datum.root j)) (c₀ (D.datum.root j)) with h | h | h
  · exact ⟨fun _ => hl j j.property (sub_pos.mpr h), fun he => (h.not_ge he).elim⟩
  · have hj := hc.2.2.1 j (sub_eq_zero.mpr h.symm)
    have hd := ht.iwahoriWeyl_displacement h₀ a.property v₀ h₀
    rw [ha _ h₀, add_sub_cancel_left] at hd
    rw [hj.2 l hd]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  · obtain ⟨i, hi⟩ := C.exists_neg_root j
    have hi' : 0 < (c₀ - v₀) (D.datum.root i) := by
      rw [hi, map_neg, LinearMap.sub_apply, neg_pos]
      exact sub_neg.mpr h
    have he := hl i i.property hi'
    rw [hi, map_neg, neg_nonneg] at he
    exact ⟨fun hs => (h.not_ge hs).elim, fun _ => he⟩

private theorem walls_of_lifts (ht : C.Realizes t)
    (hLift : ∀ n : t.iwahoriWeyl v₀, ∃ g, C.Lifts t n g) (n : t.iwahoriWeyl v₀)
    (H : Set (ToralPoint D ℚ)) (hH : t.IsWall H) : t.IsWall (n.val '' H) := by
  obtain ⟨_, hn⟩ := hLift n
  exact hn.isWall_image ht ht.coordinates hH

/-- A wall separating `w⁻¹ c₀` from `c₀` contains the position fixed by `w`. -/
private theorem spherical_wall (ht : C.Realizes t) (h₀ : t.Position v₀)
    (hc : t.Adapted v₀ c₀ q) (hLift : ∀ n : t.iwahoriWeyl v₀, ∃ g, C.Lifts t n g)
    (w : t.Spherical v₀) {H : Set (ToralPoint D ℚ)}
    (h : H ∈ t.crossingWalls ((w.val⁻¹).val c₀) c₀) : v₀ ∈ H := by
  have hx := Transport.position_iwahoriWeyl w.val⁻¹ hc.1.1
  have hH : t.IsWall H := h.1
  have cut : (segment ℚ v₀ ((w.val⁻¹).val c₀) ∩ H).Nonempty ∨
      (segment ℚ v₀ c₀ ∩ H).Nonempty := by
    obtain ⟨j, c, rfl, -, -⟩ := hH
    have hs := (Transport.separates_rootLevel_iff hx hc.1.1 j c).mp h.2
    rw [Transport.segment_inter_rootLevel_iff h₀ hx, Transport.segment_inter_rootLevel_iff h₀ hc.1.1]
    rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases le_total (v₀ (D.datum.root j)) c with h | h
    · exact Or.inr (Or.inl ⟨h, h₂.le⟩)
    · exact Or.inl (Or.inr ⟨h₁.le, h⟩)
    · exact Or.inl (Or.inl ⟨h, h₂.le⟩)
    · exact Or.inr (Or.inr ⟨h₁.le, h⟩)
  rcases cut with ⟨z, hz, hz'⟩ | ⟨z, hz, hz'⟩
  · have hseg : w.val.val z ∈ segment ℚ v₀ c₀ := by
      have hy := Transport.iwahoriWeyl_image_segment w.val h₀ hx
      change _ = segment ℚ (w.val.val v₀) (w.val.val (w.val.val.symm c₀)) at hy
      rw [w.property, Equiv.apply_symm_apply] at hy
      rw [← hy]
      exact Set.mem_image_of_mem w.val.val hz
    have he := hc.2.1 _ (ht.walls_of_lifts hLift w.val H hH) _ hseg ⟨z, hz', rfl⟩
    exact (w.val.val.injective (he.trans w.property.symm)) ▸ hz'
  · exact hc.2.1 H hH z hz hz' ▸ hz'

/-- A dominant translation on the right of a spherical element adds its length. -/
theorem length_spherical_mul (ht : C.Realizes t) (h₀ : t.Position v₀)
    (hc : t.Adapted v₀ c₀ q) (hLift : ∀ n : t.iwahoriWeyl v₀, ∃ g, C.Lifts t n g)
    (w : t.Spherical v₀) (a : t.iwahoriWeyl v₀) (l : ToralPoint D ℚ)
    (ha : t.IsTranslation a l) (hl : Dominant R v₀ c₀ l) :
    t.length c₀ ↑(w.val * a) = t.length c₀ w.val + t.length c₀ a := by
  apply Transport.length_mul_of_disjoint (fun _ _ => ht.finite_separating_walls)
    (ht.walls_of_lifts hLift) hc.1 w.val a
  apply Set.disjoint_left.mpr
  intro H hm hn
  have hv := ht.spherical_wall h₀ hc hLift w hm
  obtain ⟨j, c, rfl, -, -⟩ := hn.1
  have he : v₀ (D.datum.root j) = c := hv.2
  have hs := (Transport.separates_rootLevel_iff hc.1.1
    (Transport.position_iwahoriWeyl a hc.1.1) j c).mp hn.2
  rw [ha _ hc.1.1, LinearMap.add_apply, ← he] at hs
  have hs' := ht.dominant_sign h₀ hc ha hl j
  rcases hs with ⟨h, h'⟩ | ⟨h', h⟩
  · linarith [hs'.2 h.le]
  · linarith [hs'.1 h.le]

/-- The lengths of two dominant translations add even on the chamber boundary. -/
theorem length_dominant_mul (ht : C.Realizes t) (h₀ : t.Position v₀)
    (hc : t.Adapted v₀ c₀ q) (hLift : ∀ n : t.iwahoriWeyl v₀, ∃ g, C.Lifts t n g)
    (a b : t.iwahoriWeyl v₀) (l m : ToralPoint D ℚ) (ha : t.IsTranslation a l)
    (hb : t.IsTranslation b m) (hl : Dominant R v₀ c₀ l) (hm : Dominant R v₀ c₀ m) :
    t.length c₀ ↑(a * b) = t.length c₀ a + t.length c₀ b := by
  apply Transport.length_mul_of_disjoint (fun _ _ => ht.finite_separating_walls)
    (ht.walls_of_lifts hLift) hc.1 a b
  apply Set.disjoint_left.mpr
  intro H hx hy
  obtain ⟨j, c, rfl, -, -⟩ := hx.1
  have hp := Transport.position_iwahoriWeyl a⁻¹ hc.1.1
  have h₁ := (Transport.separates_rootLevel_iff hp hc.1.1 j c).mp hx.2
  have h₂ := (Transport.separates_rootLevel_iff hc.1.1
    (Transport.position_iwahoriWeyl b hc.1.1) j c).mp hy.2
  have hinv : c₀ = (a⁻¹).val c₀ + l := (a.val.apply_symm_apply c₀).symm.trans (ha _ hp)
  have he := LinearMap.congr_fun hinv (D.datum.root j)
  rw [LinearMap.add_apply] at he
  rw [hb _ hc.1.1, LinearMap.add_apply] at h₂
  have sl := ht.dominant_sign h₀ hc ha hl j
  have sm := ht.dominant_sign h₀ hc hb hm j
  rcases le_total (v₀ (D.datum.root j)) (c₀ (D.datum.root j)) with h | h
  · have hlt : c < c₀ (D.datum.root j) := by
      rcases h₁ with ⟨-, hh⟩ | ⟨hh, hh'⟩
      · exact hh
      · linarith [sl.1 h]
    rcases h₂ with ⟨h', -⟩ | ⟨h', -⟩ <;> linarith [sm.1 h]
  · have hlt : c₀ (D.datum.root j) < c := by
      rcases h₁ with ⟨hh, hh'⟩ | ⟨hh, -⟩
      · linarith [sl.2 h]
      · exact hh
    rcases h₂ with ⟨-, h'⟩ | ⟨-, h'⟩ <;> linarith [sm.2 h]

end Chart.Realizes
end Langlands.Endoscopy.Weighted.Facet
