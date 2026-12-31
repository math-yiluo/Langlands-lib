import Langlands.Endoscopy.Weighted.FacetPointIndex
import Langlands.Endoscopy.Weighted.FacetFixerSegment
import Langlands.Endoscopy.Weighted.FacetAlcoveRigidity
import Langlands.Endoscopy.Weighted.FacetAlcoveTopology

/-! # From the two index bounds to the directed alcove index -/

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

attribute [local instance] fixerTopology

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t : Transport R k} {b : Words W} {N : ℕ}
  {p v q z : ToralPoint D ℚ}

omit [Finite k] in
private theorem move_position (hp : t.Position p) (hv : t.Position v) (hq : t.Position q)
    (s : ℚ) : t.Position (p + s • (v - q)) := by
  intro τ a
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
  rw [eq_sub_of_add_eq (hp τ a), eq_sub_of_add_eq (hv τ a), eq_sub_of_add_eq (hq τ a)]
  ring

namespace Chart.Realizes

variable (hc : C.Realizes t) (hN : WaldspurgerGood N (ringChar k))
  (hr : Module.finrank ℤ D.X ≤ N) (hb : C.NormalizedBy b)
  (short : FixerStepBoundStatement.{i,x,y,r,u})

include hc in
private theorem small_direction (hp : t.Regular p) (hv : t.Position v) (hq : t.Position q) :
    ∃ s : ℚ, 0 < s ∧ C.alcoveFixer t p ≤ C.fixer (p + s • (v - q)) := by
  have hx : t.Position (p + (v - q)) := by simpa using move_position hp.1 hv hq 1
  obtain ⟨s, hs, -, hpos, halc⟩ := hc.small_segment hp hx
  rw [add_sub_cancel_left] at hpos halc
  exact ⟨s, hs, fun g hg => mem_alcoveFixer_iff.mp hg _ hpos halc⟩

include hc hN hr hb short in
private theorem point_bound (f : C.Coordinates) (hp : t.Regular p) (hq : t.Position q) :
    (C.fixer q).relIndex (C.alcoveFixer t p) ≤ (f.lattice q 0).relIndex (f.lattice p 0) := by
  obtain ⟨s, hs, hle⟩ := hc.small_direction hp hp.1 hq
  have hz := move_position hp.1 hp.1 hq s
  have h₀ : C.alcoveFixer t p ≤ C.fixer p :=
    fun g hg => mem_alcoveFixer_iff.mp hg p hp.1 hp.sameAlcove
  have hfin := hc.fixer_relIndex_ne_zero hN hr hb hp.1 hq
  exact (Subgroup.relIndex_le_of_le_right (le_inf h₀ hle)
    (mt (Subgroup.relIndex_eq_zero_of_le_right inf_le_left) hfin)).trans
      (hc.fixer_relIndex_bound short hN hr hb f hz hp.1 hq (Iwahori.mem_openSegment_before p q hs))

include hc hN hr hb short in
private theorem extend_in_alcove (f : C.Coordinates) (hp : t.Position p)
    (hv : t.Position v) (hq : t.Position q) (hd : v ∈ openSegment ℚ p q)
    (ha : t.SameAlcove v q) : C.fixer v ⊓ C.fixer p ≤ C.fixer q := by
  have h := hc.fixer_relIndex_bound short hN hr hb f hp hv hq hd
  rw [AddSubgroup.relIndex_eq_one.mpr (hc.lattice_zero_le_of_sameAlcove f hv hq ha)] at h
  have hn : (C.fixer q).relIndex (C.fixer v ⊓ C.fixer p) ≠ 0 :=
    mt (Subgroup.relIndex_eq_zero_of_le_right inf_le_left)
      (hc.fixer_relIndex_ne_zero hN hr hb hv hq)
  exact Subgroup.relIndex_eq_one.mp (le_antisymm h (Nat.pos_of_ne_zero hn))

include hc hN hr hb short in
/-- Fixing a regular `q` and short segments in all directions at another
position suffices to fix the entire alcove of `q`. -/
private theorem whole_alcove (f : C.Coordinates) (hp : t.Position p) (hq : t.Regular q)
    {g : rationalPoints C.G} (hg : g ∈ C.fixer q)
    (hnear : ∀ x y, t.Position x → t.Position y →
      ∃ s : ℚ, 0 < s ∧ g ∈ C.fixer (p + s • (x - y))) :
    g ∈ C.alcoveFixer t q := by
  obtain ⟨s, hs, hs', hv, hqv⟩ := hc.small_segment hq hp
  let v := q + s • (p - q)
  have hseg : v ∈ segment ℚ q p := by
    rw [segment_eq_image']
    exact ⟨s, ⟨hs.le, hs'⟩, rfl⟩
  have hgp : g ∈ C.fixer p := by
    obtain ⟨r, -, h⟩ := hnear p p hp hp
    simpa using h
  have hgv : g ∈ C.fixer v := C.fixer_inf_le_of_segment hseg ⟨hg, hgp⟩
  refine mem_alcoveFixer_iff.mpr fun z hz hqz => ?_
  obtain ⟨r, hr', hgr⟩ := hnear v z hv hz
  have hpos := move_position hv hv hz (s * r)
  have hseg' : v + (s * r) • (v - z) ∈ segment ℚ q (p + r • (v - z)) := by
    rw [segment_eq_image']
    refine ⟨s, ⟨hs.le, hs'⟩, ?_⟩
    change q + s • (p + r • (v - z) - q) = v + (s * r) • (v - z)
    rw [add_sub_right_comm, smul_add, smul_smul, ← add_assoc]
  exact hc.extend_in_alcove hN hr hb short f hpos hv hz (Iwahori.mem_openSegment_before v z (mul_pos hs hr'))
    (hqv.symm.trans hqz hv hq.1 hz) ⟨hgv, C.fixer_inf_le_of_segment hseg' ⟨hg, hgr⟩⟩

include hc hN hr hb in
private theorem finite_point (hp : t.Regular p) (hq : t.Position q) :
    (C.fixer q).relIndex (C.alcoveFixer t p) ≠ 0 :=
  mt (Subgroup.relIndex_eq_zero_of_le_right
    (show C.alcoveFixer t p ≤ C.fixer p from
      fun _ hg => mem_alcoveFixer_iff.mp hg p hp.1 hp.sameAlcove))
    (hc.fixer_relIndex_ne_zero hN hr hb hp.1 hq)

include hc hN hr hb short in
private theorem upper (f : C.Coordinates) (hp : t.Regular p) (hq : t.Regular q) :
    (C.alcoveFixer t q).relIndex (C.alcoveFixer t p) ≤
      (f.lattice q 0).relIndex (f.lattice p 0) := by
  have hle : C.fixer q ⊓ C.alcoveFixer t p ≤ C.alcoveFixer t q := by
    rintro g ⟨hg, h⟩
    refine hc.whole_alcove hN hr hb short f hp.1 hq hg fun x y hx hy => ?_
    obtain ⟨s, hs, hle⟩ := hc.small_direction hp hx hy
    exact ⟨s, hs, hle h⟩
  have hfin := hc.finite_point hN hr hb hp hq.1
  have h := Subgroup.relIndex_le_of_le_left hle
    (Subgroup.relIndex_inf_ne_zero hfin (by simp))
  rw [Subgroup.inf_relIndex_right] at h
  exact h.trans (hc.point_bound hN hr hb short f hp hq.1)

include hc hN hr hb short in
private theorem lower_integral (lower : CocharacterIndexBoundStatement.{i,x,y,r,u})
    (f : C.Coordinates) (hp : t.Regular p) (hz : t.Position z)
    {w : D.X →ₗ[ℤ] ℤ} (hw : ∀ τ χ, w (t.weight τ χ) = w χ)
    (hd : ∀ a : R, (w (D.datum.root a) : ℚ) = (z - p) (D.datum.root a)) :
    (f.lattice z 0).relIndex (f.lattice p 0) ≤ (C.fixer z).relIndex (C.alcoveFixer t p) := by
  obtain ⟨g, hmap, hle⟩ := lower hN hr hb hc hp.1 hz hw hd f (C.alcoveFixer t p)
    (isOpen_alcoveFixer hN hr hb hc hp.1 f) (isCompact_alcoveFixer hN hr hb hc hp f)
  have hsub : C.fixer z ⊓ C.alcoveFixer t p ≤
      (C.alcoveFixer t p).map (MulAut.conj g).toMonoidHom := by
    rintro a ⟨haz, hap⟩
    have ht (v : ToralPoint D ℚ) :
        (MulAut.conj g).symm a ∈ C.fixer v ↔ a ∈ C.fixer (v + (z - p)) := by
      rw [← hmap, Subgroup.mem_map_equiv]
    have hpos : t.Position (p + (p - z)) := by simpa using move_position hp.1 hp.1 hz 1
    rw [Subgroup.mem_map_equiv]
    refine hc.whole_alcove hN hr hb short f hpos hp ((ht p).mpr ?_) fun x y hx hy => ?_
    · simpa using haz
    · obtain ⟨s, hs, hs'⟩ := hc.small_direction hp hx hy
      refine ⟨s, hs, (ht _).mpr ?_⟩
      rw [show p + (p - z) + s • (x - y) + (z - p) = p + s • (x - y) by abel]
      exact hs' hap
  have hfin := hc.finite_point hN hr hb hp hz
  have h := Subgroup.relIndex_le_of_le_left hsub
    (Subgroup.relIndex_inf_ne_zero hfin (by simp))
  rw [Subgroup.inf_relIndex_right] at h
  exact hle.trans h

include hc hN hr hb short in
/-- The two group comparisons suffice for the directed index identity
between arbitrary regular positions. -/
theorem alcoveFixer_relIndex_of_bounds (lower : CocharacterIndexBoundStatement.{i,x,y,r,u})
    (f : C.Coordinates) (hp : t.Regular p) (hq : t.Regular q) :
    (C.alcoveFixer t q).relIndex (C.alcoveFixer t p) =
      (f.lattice q 0).relIndex (f.lattice p 0) := by
  refine le_antisymm (hc.upper hN hr hb short f hp hq) ?_
  obtain ⟨m, hm, w, hw, he⟩ := hc.integral_displacement hp.1 hq.1
  let z := p + (m : ℚ) • (q - p)
  have hz : t.Position z := hp.1.affine hq.1 _
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hqz : q ∈ segment ℚ p z := by
    rw [segment_eq_image']
    refine ⟨(m : ℚ)⁻¹, ⟨by positivity, inv_le_one_of_one_le₀ hm'⟩, ?_⟩
    change p + (m : ℚ)⁻¹ • (z - p) = q
    simp [z, smul_smul, hm.ne']
  have hd (a : R) : (w (D.datum.root a) : ℚ) = (z - p) (D.datum.root a) := by
    simp [he, z]
  have hbnd := hc.point_bound hN hr hb short f hq hz
  have hpos := (Nat.pos_of_ne_zero (hc.finite_point hN hr hb hq hz)).trans_le hbnd
  let : IsTopologicalGroup (rationalPoints C.G) := rationalPoint_isTopologicalGroup F C.G
  have hfin := Iwahori.relIndex_ne_zero (isOpen_alcoveFixer hN hr hb hc hq.1 f)
    (isCompact_alcoveFixer hN hr hb hc hp f)
  apply le_of_mul_le_mul_left _ hpos
  rw [hc.lattice_relIndex_segment f 0 hp.1 hz hqz]
  exact (hc.lower_integral hN hr hb short lower f hp hz hw hd).trans
    ((Iwahori.relIndex_triangle (hc.finite_point hN hr hb hq hz) hfin).trans
      (Nat.mul_le_mul_right _ hbnd))

end Chart.Realizes
end Langlands.Endoscopy.Weighted.Facet
