import Langlands.Endoscopy.Weighted.FacetPointIndex
import Langlands.Endoscopy.Weighted.FacetAlcoveRigidity

/-! # The lattice index as a product of wall parameters -/

namespace Langlands.Endoscopy.Weighted.Facet.Iwahori

open Nonstandard

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {p v w q : ToralPoint D ℚ}

private def halfWalls (t : Transport R k) (v q : ToralPoint D ℚ) :
    Set (Set (ToralPoint D ℚ)) :=
  {H | t.IsWall H ∧ (segment ℚ v q ∩ H).Nonempty ∧ q ∉ H}

private theorem half_iff (hv : t.Position v) (hq : t.Position q) (a : R) (c : ℚ)
    (h : t.IsWall (t.rootLevel a c)) :
    t.rootLevel a c ∈ halfWalls t v q ↔
      (v (D.datum.root a) ≤ c ∧ c < q (D.datum.root a)) ∨
      (q (D.datum.root a) < c ∧ c ≤ v (D.datum.root a)) := by
  simp only [halfWalls, Set.mem_ofPred_eq, h, true_and, Transport.segment_inter_rootLevel_iff hv hq]
  simp only [Transport.rootLevel, Set.mem_ofPred_eq, hq, true_and]
  grind

private theorem split_half (hv : t.Position v) (hq : t.Position q)
    (hw : w ∈ segment ℚ v q) :
    halfWalls t v q = halfWalls t w q ∪ halfWalls t v w ∧
      Disjoint (halfWalls t w q) (halfWalls t v w) := by
  have hw' := hv.segment hq hw
  have he (H : Set (ToralPoint D ℚ)) :
      (H ∈ halfWalls t v q ↔ H ∈ halfWalls t w q ∨ H ∈ halfWalls t v w) ∧
      (H ∈ halfWalls t w q → H ∉ halfWalls t v w) := by
    by_cases hH : t.IsWall H
    · obtain ⟨a, c, rfl, _⟩ := id hH
      have h : (v (D.datum.root a) ≤ w (D.datum.root a) ∧ w (D.datum.root a) ≤ q (D.datum.root a)) ∨
          (q (D.datum.root a) ≤ w (D.datum.root a) ∧ w (D.datum.root a) ≤ v (D.datum.root a)) :=
        (Transport.segment_inter_rootLevel_iff hv hq a _).mp ⟨w, hw, hw', rfl⟩
      rw [half_iff hv hq a c hH, half_iff hw' hq a c hH, half_iff hv hw' a c hH]
      grind
    · simp [halfWalls, hH]
  exact ⟨Set.ext fun H => (he H).1, Set.disjoint_left.mpr fun {H} => (he H).2⟩

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P}

private theorem finite_half (hc : C.Realizes t) (hv : t.Position v) (hq : t.Position q) :
    (halfWalls t v q).Finite :=
  (hc.finite_walls_segment hv hq).subset fun _ h => ⟨h.1, h.2.1⟩

private theorem half_step (hc : C.Realizes t) {e : ℕ} {f : C.Coordinates} (hg : f.Gridded e)
    (hp : t.Regular p) (hv : t.Position v) (hq : t.Position q)
    (hd : v ∈ openSegment ℚ p q) (hs : NoCrossing R e v q) :
    halfWalls t v q = {H | t.IsWall H ∧ v ∈ H} := by
  ext H
  by_cases hH : t.IsWall H
  · obtain ⟨a, c, rfl, ⟨u, ⟨hu, hu'⟩, ha⟩, _⟩ := id hH
    have hc' := hc.occurs_onGrid hg hu ha
    rw [rootDepth, zero_sub, hu'] at hc'
    have hzero : OnGrid e 0 := ⟨0, by simp⟩
    have h₁ : v (D.datum.root a) < c → q (D.datum.root a) ≤ c := by
      intro h
      have := hs (some a) none (-c) 0 hc' hzero (by simp only [coordShift]; linarith)
      simp only [coordShift] at this
      linarith
    have h₂ : c < v (D.datum.root a) → c ≤ q (D.datum.root a) := by
      intro h
      have := hs none (some a) 0 (-c) hzero hc' (by simp only [coordShift]; linarith)
      simp only [coordShift] at this
      linarith
    have hne : v (D.datum.root a) = c → q (D.datum.root a) ≠ c := by
      intro he he'
      apply hp.2 _ hH
      refine ⟨hp.1, ?_⟩
      have h₃ := mem_toward_of_openSegment hd a
      have h₄ := mem_toward_of_openSegment (p := q) (q := p)
        (by rwa [openSegment_symm]) (v := v) a
      simp only [toward, Set.mem_ofPred_eq] at h₃ h₄
      grind
    rw [half_iff hv hq a c hH, Set.mem_ofPred_eq, and_iff_right hH]
    simp only [Transport.rootLevel, Set.mem_ofPred_eq, hv, true_and]
    grind
  · simp [halfWalls, hH]

/-- Multiply the single-wall calculations along a directed segment. -/
theorem lattice_wall_product (wall : WallProductStatement.{i,x,y,r,u})
    {W : Set D.I} {b : Words W} {N : ℕ}
    (hN : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hb : C.NormalizedBy b) (hc : C.Realizes t) (f : C.Coordinates)
    (hv : t.Regular v) (hq : t.Regular q) :
    ((f.lattice q 0).relIndex (f.lattice v 0) : ℝ) =
      ∏ᶠ (H : Set (ToralPoint D ℚ)) (_ : t.IsWall H ∧ Separates H v q), t.wallParam H := by
  obtain ⟨e, he, -, -, hg⟩ := denominatorStatement hc f
  let Q := fun x y => t.Position x → t.Position y → ∀ p, t.Regular p → x ∈ openSegment ℚ p y →
    ((f.lattice y 0).relIndex (f.lattice x 0) : ℝ) = ∏ᶠ H ∈ halfWalls t x y, t.wallParam H
  have hall : ∀ x y, Q x y := by
    apply NoCrossing.segment_induction R he Q
    · intro x y hs hx hy p hp hd
      rw [Chart.Coordinates.lattice_relIndex_of_noCrossing hc hg hx hy hd hs,
        half_step hc hg hp hx hy hd hs]
      exact (wall hN hr hb hc hx hp).symm
    · intro x z y hz h₁ h₂ hx hy p hp hd
      have hz' := openSegment_subset_segment ℚ x y hz
      have hpos := hx.segment hy hz'
      obtain ⟨h₃, h₄⟩ := split_openSegment hd hz
      obtain ⟨heq, hdis⟩ := split_half hx hy hz'
      rw [← hc.lattice_relIndex_segment f 0 hx hy hz', Nat.cast_mul,
        h₂ hpos hy p hp h₄, h₁ hx hpos p hp h₃, heq]
      exact (finprod_mem_union (f := t.wallParam) hdis (finite_half hc hpos hy)
        (finite_half hc hx hpos)).symm
  have hpos : t.Position (v + (v - q)) := by
    simpa using hv.1.affine hq.1 (-1)
  obtain ⟨s, hs, -, hp, ha⟩ := hc.small_segment hv hpos
  rw [add_sub_cancel_left] at hp ha
  have hd := mem_openSegment_before v q hs
  have heq : halfWalls t v q = {H | t.IsWall H ∧ Separates H v q} := by
    ext H
    by_cases hH : t.IsWall H
    · simp [halfWalls, Separates, hH, hv.2 H hH, hq.2 H hH]
    · simp [halfWalls, hH]
  rw [hall v q hv.1 hq.1 _ (ha.regular hp) hd, heq]
  rfl

end Langlands.Endoscopy.Weighted.Facet.Iwahori
