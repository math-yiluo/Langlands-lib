import Langlands.Endoscopy.Weighted.FacetAlcoveClosure
import Langlands.Endoscopy.Weighted.FacetWallSeparation
import Langlands.Endoscopy.Weighted.FacetOppositeGrade

/-! # Small displacements inside a closed alcove -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Filter
open scoped CategoryTheory.MonObj _root_.Topology

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {R I : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v y p l : ToralPoint D ℚ}

namespace Transport

/-- On a fixed root level, occurrence of that root is independent of the
position. Retain only the coordinates with unchanged root value. -/
theorem Occurs.of_same_level (hv : t.Position v) (hy : t.Position y) {a : R}
    {d : ℚ} (h : t.Occurs y d a) (ha : v (D.datum.root a) = y (D.datum.root a)) :
    t.Occurs v d a := by
  classical
  obtain ⟨z, ⟨-, hd, -, hz⟩, hza⟩ := h
  let keep (b : R) := v (D.datum.root b) = y (D.datum.root b)
  let x : Residues R k := (0, fun b => if keep b then z.2 b else 0)
  have hkeep (τ : TameOperator k) (b : R) : keep (t.index τ b) ↔ keep b := by
    unfold keep
    constructor <;> intro e <;> linarith [hv τ b, hy τ b]
  refine ⟨x, ⟨fun _ => rfl, ?_, ?_, ?_⟩, by simpa [x, keep, ha] using hza⟩
  · intro b hb
    by_cases e : keep b
    · have hr : rootDepth v d b = rootDepth y d b := by
        unfold keep at e
        rw [rootDepth, rootDepth, e]
      rw [hr] at hb
      simp [x, e, hd b hb]
    · simp [x, e]
  · intro τ χ
    simp [x]
  · intro τ b
    by_cases e : keep b
    · have hr : rootDepth v d b = rootDepth y d b := by
        unfold keep at e
        rw [rootDepth, rootDepth, e]
      simp only [x, ite_eq_left e, ite_eq_left ((hkeep τ b).mpr e), hr, hz τ b]
    · simp [x, e, hkeep]

/-- If a displacement respects the signs of the occurring roots and no new
wall is encountered, its endpoint remains in the closed alcove. -/
theorem InClosure.of_no_new_wall (hc : t.InClosure v p) (hv : t.Position v)
    (hp : t.Regular p) (hy : t.Position y)
    (hwall : ∀ H, t.IsWall H → (segment ℚ v y ∩ H).Nonempty → v ∈ H)
    (hs : ∀ a : R, t.Occurs v 0 a →
      ((y - v) (D.datum.root a) < 0 → (p - v) (D.datum.root a) < 0) ∧
      (0 < (y - v) (D.datum.root a) → 0 < (p - v) (D.datum.root a))) :
    t.InClosure y p := by
  rintro H hH z hz hZ
  have hh := hH
  obtain ⟨a, c, rfl, ⟨x, ⟨hx, hxc⟩, hxa⟩, -⟩ := hh
  have hn : p (D.datum.root a) ≠ c := fun h => hp.2 _ hH ⟨hp.1, h⟩
  have hsep := (segment_inter_rootLevel_iff hy hp.1 a c).mp ⟨z, hz, hZ⟩
  have hvc : v (D.datum.root a) = c := by
    by_contra hne
    have h₁ : ¬(segment ℚ v y ∩ t.rootLevel a c).Nonempty := fun h => hne (hwall _ hH h).2
    have h₂ : ¬(segment ℚ v p ∩ t.rootLevel a c).Nonempty := by
      rintro ⟨u, hu, hu'⟩
      have e := hc _ hH u hu hu'
      exact hne (e ▸ hu'.2)
    rw [segment_inter_rootLevel_iff hv hy] at h₁
    rw [segment_inter_rootLevel_iff hv hp.1] at h₂
    grind
  have ha := hs a (hxa.of_same_level hv hx (hvc.trans hxc.symm))
  simp only [LinearMap.sub_apply, hvc, sub_neg, sub_pos] at ha
  have hyc : y (D.datum.root a) = c := by grind
  obtain ⟨s, r, -, -, hsr, rfl⟩ := hz
  have he := hZ.2
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hyc] at he
  have hr : r * (p (D.datum.root a) - c) = 0 := by linear_combination he - c * hsr
  have hr0 := (mul_eq_zero.mp hr).resolve_right (sub_ne_zero.mpr hn)
  rw [hr0, add_zero] at hsr
  rw [hr0, hsr, one_smul, zero_smul, add_zero]

end Transport

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {N : ℕ} {W : Words I}

namespace Chart.Realizes

/-- Along any ray from a position, a sufficiently short initial segment
meets only walls through the starting point. -/
theorem short_ray (ht : C.Realizes t) (hv : t.Position v) (hl : t.Position (v + l)) :
    ∃ s : ℚ, 0 < s ∧ t.Position (v + s • l) ∧
      ∀ H, t.IsWall H → (segment ℚ v (v + s • l) ∩ H).Nonempty → v ∈ H := by
  let U := {H | t.IsWall H ∧ (segment ℚ v (v + l) ∩ H).Nonempty}
  have hf : U.Finite := ht.finite_walls_segment hv hl
  have hs (s : ℚ) (h : 0 < s) (h' : s < 1) : v + s • l ∈ segment ℚ v (v + l) :=
    ⟨1 - s, s, sub_nonneg.mpr h'.le, h.le, by ring, by module⟩
  have hall : ∀ᶠ s : ℚ in 𝓝[>] 0, ∀ H ∈ U,
      (segment ℚ v (v + s • l) ∩ H).Nonempty → v ∈ H := by
    apply (eventually_all_finite hf).mpr
    rintro _ ⟨⟨a, c, rfl, -, -⟩, -⟩
    by_cases hvc : v (D.datum.root a) = c
    · exact Eventually.of_forall fun _ _ => ⟨hv, hvc⟩
    have htend : Tendsto (fun s : ℚ => (v + s • l) (D.datum.root a)) (𝓝[>] 0)
        (𝓝 (v (D.datum.root a))) := by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      have hcont : Continuous (fun s : ℚ => v (D.datum.root a) + s * l (D.datum.root a)) :=
        by fun_prop
      simpa using ((hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    rcases lt_or_gt_of_ne hvc with hlt | hgt
    · filter_upwards [self_mem_nhdsWithin, htend.eventually (gt_mem_nhds hlt),
        eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (zero_lt_one : (0 : ℚ) < 1))]
        with s h hsc h'
      intro hmeet
      have := (Transport.segment_inter_rootLevel_iff hv (hv.segment hl (hs s h h')) a c).mp hmeet
      exact False.elim (by rcases this with ⟨_, h⟩ | ⟨_, h⟩; exact hsc.not_ge h; exact hlt.not_ge h)
    · filter_upwards [self_mem_nhdsWithin, htend.eventually (lt_mem_nhds hgt),
        eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (zero_lt_one : (0 : ℚ) < 1))]
        with s h hsc h'
      intro hmeet
      have := (Transport.segment_inter_rootLevel_iff hv (hv.segment hl (hs s h h')) a c).mp hmeet
      exact False.elim (by rcases this with ⟨h, _⟩ | ⟨h, _⟩; exact hgt.not_ge h; exact hsc.not_ge h)
  obtain ⟨s, hpos, hlt, h⟩ := ((show ∀ᶠ s : ℚ in 𝓝[>] 0, 0 < s from self_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (zero_lt_one : (0 : ℚ) < 1))).and hall)).exists
  have hy := hs s hpos hlt
  refine ⟨s, hpos, hv.segment hl hy, fun H hH hmeet => h H ⟨hH, ?_⟩ hmeet⟩
  obtain ⟨z, hz, hz'⟩ := hmeet
  exact ⟨z, (convex_segment v (v + l)).segment_subset (left_mem_segment ℚ _ _) hy hz, hz'⟩

/-- A ray compatible with the negative roots through the point starts
inside the closure of the prescribed alcove. -/
theorem ray_inClosure (ht : C.Realizes t) (hN : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hw : C.NormalizedBy W) (hv : t.Position v)
    (hp : t.Regular p) (hc : t.InClosure v p) (hl : t.Position (v + l))
    (hneg : ∀ a : R, t.Occurs v 0 a → l (D.datum.root a) < 0 → (p - v) (D.datum.root a) < 0) :
    ∃ s : ℚ, 0 < s ∧ t.Position (v + s • l) ∧ t.InClosure (v + s • l) p := by
  obtain ⟨s, hs, hy, hwall⟩ := ht.short_ray hv hl
  refine ⟨s, hs, hy, hc.of_no_new_wall hv hp hy hwall ?_⟩
  intro a ha
  rw [add_sub_cancel_left, LinearMap.smul_apply, smul_eq_mul]
  constructor
  · exact fun h => hneg a ha (neg_of_mul_neg_right h hs.le)
  · intro h
    obtain ⟨b, hb, hb'⟩ := ha.exists_opposite hN hr hw ht hv
    have h' := hneg b hb'
    rw [hb, map_neg, map_neg, neg_lt_zero, neg_lt_zero] at h'
    exact h' (pos_of_mul_pos_right h hs.le)

end Chart.Realizes
end Langlands.Endoscopy.Weighted.Facet
