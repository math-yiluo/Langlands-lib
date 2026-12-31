import Langlands.Endoscopy.Weighted.FacetIwahoriMotion
import Langlands.Endoscopy.Weighted.FacetSpecialTameProof
import Langlands.Endoscopy.Weighted.FacetFixerOpenCompact
import Langlands.Endoscopy.Weighted.FacetSegmentInduction
import Langlands.Endoscopy.Weighted.FacetLatticeStep
import Langlands.Endoscopy.Weighted.FacetLatticeSegment
import Langlands.Analysis.Local.CompactOpenIndexHaarProof
import Mathlib.Analysis.Convex.Basic

/-! # A comparison along a segment with a prescribed incoming direction -/

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

attribute [local instance] fixerTopology

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t : Transport R k} {b : Words W} {N : ℕ}
  {p v q : ToralPoint D ℚ}

namespace Iwahori

theorem relIndex_ne_zero {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H K : Subgroup G} (hH : IsOpen (H : Set G)) (hK : IsCompact (K : Set G)) :
    H.relIndex K ≠ 0 :=
  (Haar.finiteIndex_subgroupOf_compact_open K H hK hH).index_ne_zero

theorem relIndex_triangle {G : Type*} [Group G] {H K L : Subgroup G}
    (hH : H.relIndex K ≠ 0) (hK : K.relIndex L ≠ 0) :
    H.relIndex L ≤ H.relIndex K * K.relIndex L := by
  have h := Subgroup.relIndex_le_of_le_left inf_le_left
    (Subgroup.relIndex_inf_ne_zero (Subgroup.relIndex_ne_zero_trans hH hK) hK)
  rw [← Subgroup.relIndex_inf_mul_relIndex] at h
  exact h.trans (Nat.mul_le_mul_right _ (Subgroup.relIndex_le_of_le_right inf_le_left hH))

end Iwahori

namespace Chart.Realizes

/-- A positive multiple of the displacement on roots is integral and
comes from an invariant cocharacter. -/
theorem integral_displacement (hc : C.Realizes t) (hp : t.Position p) (hq : t.Position q) :
    ∃ m : ℕ, 0 < m ∧ ∃ w : D.X →ₗ[ℤ] ℤ, (∀ τ χ, w (t.weight τ χ) = w χ) ∧
      ∀ a : R, (w (D.datum.root a) : ℚ) = (m : ℚ) * (q - p) (D.datum.root a) := by
  obtain ⟨l, hl, he⟩ := hc.exists_direction_sub hq hp
  obtain ⟨m, hm, w, hw⟩ := SpecialTame.exists_int_multiple l
  refine ⟨m, hm, w, fun τ χ => ?_, fun a => by rw [hw, he]⟩
  have h := hw (t.weight τ χ)
  rw [hl, ← hw χ] at h
  exact_mod_cast h

theorem lattice_relIndex_segment (hc : C.Realizes t) (f : C.Coordinates) (d : ℚ)
    (hp : t.Position p) (hq : t.Position q) (hv : v ∈ segment ℚ p q) :
    (f.lattice q d).relIndex (f.lattice v d) * (f.lattice v d).relIndex (f.lattice p d) =
      (f.lattice q d).relIndex (f.lattice p d) := by
  obtain ⟨m, hm, w, hw, he⟩ := hc.integral_displacement hp hq
  apply f.lattice_relIndex_segment_of_direction d hc hv hw
  intro a
  have hm' : (0 : ℚ) < m := by positivity
  rw [← Int.cast_pos (R := ℚ), he, mul_pos_iff_of_pos_left hm', LinearMap.sub_apply, sub_pos]

/-- Depth zero is constant in an alcove. On a single step, the presence
of a nonzero obstructing coefficient would put the starting point on a wall. -/
theorem lattice_zero_le_of_sameAlcove (hc : C.Realizes t) (f : C.Coordinates)
    (hp : t.Position p) (hq : t.Position q) (hs : t.SameAlcove p q) :
    f.lattice p 0 ≤ f.lattice q 0 := by
  obtain ⟨e, he, -, -, hg⟩ := denominatorStatement hc f
  suffices ∀ x y, t.Position x → t.Position y → t.SameAlcove x y →
      f.lattice x 0 ≤ f.lattice y 0 from this p q hp hq hs
  apply NoCrossing.segment_induction R he
    (fun x y => t.Position x → t.Position y → t.SameAlcove x y → f.lattice x 0 ≤ f.lattice y 0)
  · intro x y hstep hx hy hxy X hX
    let Y : f.lattice x 0 := ⟨X, hX⟩
    refine (f.mem_lattice y 0 X).mpr ⟨((f.mem_lattice x 0 X).mp hX).1, fun a => ?_⟩
    apply (Coordinates.root_bound_step hg hstep Y a).mpr
    intro ha
    by_contra hn
    let H := t.rootLevel a (x (D.datum.root a))
    have hmem : x ∈ H := ⟨hx, rfl⟩
    have hocc : t.Occurs x 0 a := ⟨_, (hc.leading_range 0 hx f).le ⟨Y, rfl⟩, hn⟩
    exact hxy H ⟨a, _, rfl, ⟨x, hmem, hocc⟩, y, hy, fun h => ha.ne h.2⟩
      ⟨x, left_mem_segment ℚ x y, hmem⟩
  · intro x z y hz h₁ h₂ hx hy hxy
    have hz' := openSegment_subset_segment ℚ x y hz
    have hpos := hx.segment hy hz'
    have hconv := convex_segment (𝕜 := ℚ) x y
    refine (h₁ hx hpos ?_).trans (h₂ hpos hy ?_)
    · rintro H hH ⟨u, hu, huH⟩
      exact hxy H hH ⟨u, hconv.segment_subset (left_mem_segment ℚ x y) hz' hu, huH⟩
    · rintro H hH ⟨u, hu, huH⟩
      exact hxy H hH ⟨u, hconv.segment_subset hz' (right_mem_segment ℚ x y) hu, huH⟩

variable (short : FixerStepBoundStatement.{i,x,y,r,u}) (hc : C.Realizes t)
  (hN : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
  (hb : C.NormalizedBy b)

include hc hN hr hb in
theorem fixer_relIndex_ne_zero (hp : t.Position p) (hq : t.Position q) :
    (C.fixer q).relIndex (C.fixer p) ≠ 0 := by
  let : IsTopologicalGroup (rationalPoints C.G) := rationalPoint_isTopologicalGroup F C.G
  exact Iwahori.relIndex_ne_zero (fullFixerTopology hN hr hb hc hq).1
    (fullFixerTopology hN hr hb hc hp).2

include short hc hN hr hb in
/-- Remove the grid restriction in the local upper bound by multiplying
the relative indices of successive stabilizers. -/
theorem fixer_relIndex_bound (f : C.Coordinates)
    (hp : t.Position p) (hv : t.Position v) (hq : t.Position q)
    (hd : v ∈ openSegment ℚ p q) :
    (C.fixer q).relIndex (C.fixer v ⊓ C.fixer p) ≤
      (f.lattice q 0).relIndex (f.lattice v 0) := by
  obtain ⟨e, he, -, -, hg⟩ := denominatorStatement hc f
  let Q := fun x y => t.Position x → t.Position y → x ∈ openSegment ℚ p y →
    (C.fixer y).relIndex (C.fixer x ⊓ C.fixer p) ≤ (f.lattice y 0).relIndex (f.lattice x 0)
  suffices Q v q from this hv hq hd
  apply NoCrossing.segment_induction R he Q
  · exact fun x y h hx hy hx' => short hN hr hb hc he hg hp hx hy hx' h
  · intro x z y hz h₁ h₂ hx hy hx'
    obtain ⟨hxz, hzy⟩ := Iwahori.split_openSegment hx' hz
    have hz' := openSegment_subset_segment ℚ x y hz
    have hzpos := hx.segment hy hz'
    have hu := h₁ hx hzpos hxz
    have hw := h₂ hzpos hy hzy
    let J := C.fixer x ⊓ C.fixer p
    have hfin {a b : ToralPoint D ℚ} (ha : t.Position a) (hb' : t.Position b) :
        (C.fixer b).relIndex (C.fixer a ⊓ C.fixer p) ≠ 0 :=
      mt (Subgroup.relIndex_eq_zero_of_le_right inf_le_left)
        (fixer_relIndex_ne_zero hc hN hr hb ha hb')
    have hm : (C.fixer y).relIndex (C.fixer z ⊓ J) ≤
        (C.fixer y).relIndex (C.fixer z ⊓ C.fixer p) :=
      Subgroup.relIndex_le_of_le_right (inf_le_inf_left _ inf_le_right) (hfin hzpos hy)
    calc
      _ ≤ (C.fixer y ⊓ C.fixer z).relIndex J :=
        Subgroup.relIndex_le_of_le_left inf_le_left
          (Subgroup.relIndex_inf_ne_zero (hfin hx hy) (hfin hx hzpos))
      _ = (C.fixer y).relIndex (C.fixer z ⊓ J) * (C.fixer z).relIndex J :=
        (Subgroup.relIndex_inf_mul_relIndex _ _ _).symm
      _ ≤ (f.lattice y 0).relIndex (f.lattice z 0) * (f.lattice z 0).relIndex (f.lattice x 0) :=
        Nat.mul_le_mul (hm.trans hw) hu
      _ = _ := hc.lattice_relIndex_segment f 0 hx hy hz'

end Chart.Realizes
end Langlands.Endoscopy.Weighted.Facet
