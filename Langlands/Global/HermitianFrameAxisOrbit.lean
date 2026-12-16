import Langlands.Global.HermitianFrameAxisHaar

/-! # Separating a deep summand from the projected frame orbit -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

open Langlands.Shimura Set

namespace Langlands.Global.WeilSiegel

variable {R D : Type} [CommRing R] [Ring D] [Algebra R D]
    {σ : AlgebraInvolution R D} {a : Dˣ} {c e : R} {I : AddSubgroup D} {J : ℕ → AddSubgroup D}
local notation "V" => (D × D × D)

namespace FrameAxis
variable (s : FrameAxis) (H : IsFrameCongruenceLevel σ a.val I)

/-- The orbit of the chosen vector under the weighted congruence subgroup. -/
def orbit : Set V := (fun g : frameUnitary σ a.val => g.val s.vector) '' frameCongruenceSubgroup H

/-- Projection of the orbit onto the summand complementary to `e`. -/
def complementOrbit (e : R) : Set V := (fun x => (1-e) • x) '' s.orbit H

/-- The complementary part of the displaced vector. -/
def complementVector (a : Dˣ) (e : R) (x : V) : V := (1-e) • (s.vector + frameDisplacement a x)

theorem orbit_eq_inv_image : s.orbit H =
    (fun g : frameUnitary σ a.val => (g⁻¹).val s.vector) '' frameCongruenceSubgroup H := by
  ext v
  constructor <;> rintro ⟨g,hg,rfl⟩
  · exact ⟨g⁻¹,(frameCongruenceSubgroup H).inv_mem hg,by simp⟩
  · exact ⟨g⁻¹,(frameCongruenceSubgroup H).inv_mem hg,rfl⟩

theorem orbit_sub {v : V} (hv : v ∈ s.orbit H) :
    v - s.vector ∈ frameCongruenceLattice a.val I := by
  obtain ⟨g,hg,rfl⟩ := hv
  cases s
  · exact hg.1
  · exact hg.2.1

theorem orbit_norm {v : V} (hv : v ∈ s.orbit H) : framePair σ a.val v v = s.level a.val := by
  obtain ⟨g,_,rfl⟩ := hv
  exact (g.property _ _).trans (s.norm_vector σ a)

theorem complementVector_correction (he : e*e = e) (x : V) :
    s.complementVector a e (x + s.correction σ a c e x) = s.complementVector a e x := by
  have hd (w : V) : (1-e) • frameDisplacement a w = frameDisplacement a ((1-e) • w) := by
    ext <;> simp [frameDisplacement]
  rw [complementVector,complementVector,smul_add,smul_add,hd,hd,s.complement_correction σ a he]

end FrameAxis

namespace IsFrameFiltrationAt
variable [TopologicalSpace D] (h : IsFrameFiltrationAt σ a c e I J)
    (H : IsFrameCongruenceLevel σ a.val I) (s : FrameAxis)
include h

theorem subgroup_le : frameCongruenceSubgroup h.level ≤ frameCongruenceSubgroup H := by
  have hl : frameCongruenceLattice a.val (J 0) ≤ frameCongruenceLattice a.val I :=
    fun _ hx => ⟨h.le hx.1,h.le hx.2.1,h.le hx.2.2⟩
  exact fun _ hg => ⟨hl hg.1,hl hg.2.1,hl hg.2.2⟩

theorem project_lattice {v : V} (hv : v ∈ frameCongruenceLattice a.val I) :
    e • v ∈ frameCongruenceLattice a.val (J 0) := by
  rw [mem_frameCongruenceLattice, Prod.smul_fst,mul_smul_comm]
  exact ⟨h.project hv.1,h.project hv.2.1,h.project hv.2.2⟩

variable [T2Space D] [IsTopologicalRing D]

/-- The deep part of the orbit is cut out by just the level and the
congruence. Keep the full orbit condition on the complementary part. -/
theorem mem_orbit_iff (v : V) : v ∈ s.orbit H ↔
    v - s.vector ∈ frameCongruenceLattice a.val I ∧ framePair σ a.val v v = s.level a.val ∧
      (1-e) • v ∈ s.complementOrbit H e := by
  refine ⟨fun hv => ⟨s.orbit_sub H hv,s.orbit_norm H hv,v,hv,rfl⟩,?_⟩
  rintro ⟨hv,hn,w,hw,he⟩
  have hd : v-w ∈ frameCongruenceLattice a.val I := by
    simpa only [sub_sub_sub_cancel_right] using
      (frameCongruenceLattice a.val I).sub_mem hv (s.orbit_sub H hw)
  have hf : e • (v-w) = v-w := by
    have hz : (1-e) • (v-w) = 0 := by rw [smul_sub,← he,sub_self]
    rw [sub_smul,one_smul] at hz
    exact (sub_eq_zero.mp hz).symm
  obtain ⟨g,hg,rfl⟩ := hw
  let u := (g⁻¹).val v
  have hu : u - s.vector ∈ frameCongruenceLattice a.val (J 0) := by
    have hd' := H.mapsTo ((frameCongruenceSubgroup H).inv_mem hg) hd
    have hp := h.project_lattice hd'
    change e • g.val.symm (v - g.val s.vector) ∈ frameCongruenceLattice a.val (J 0) at hp
    change g.val.symm v - s.vector ∈ _
    rw [← map_smul,hf,map_sub,LinearEquiv.symm_apply_apply] at hp
    exact hp
  have hu' : framePair σ a.val u u = s.level a.val := ((g⁻¹).property v v).trans hn
  have hl : ∃ k ∈ frameCongruenceSubgroup h.level, k.val s.vector = u := by
    cases s
    · exact h.lift_first u hu hu'
    · exact h.lift_middle u hu hu'
  obtain ⟨k,hk,hku⟩ := hl
  refine ⟨g*k,(frameCongruenceSubgroup H).mul_mem hg (h.subgroup_le H hk),?_⟩
  change g.val (k.val s.vector) = v
  rw [hku]; exact g.val.apply_symm_apply v

/-- In corrected displacement coordinates the deep level is linear and the
complementary orbit test is unchanged. -/
theorem displaced_mem_orbit_iff (x : V) :
    s.vector + frameDisplacement a x ∈ s.orbit H ↔ x ∈ frameCube I ∧
      s.deviation σ a e (x + s.correction σ a c e x) = 0 ∧
      s.complementVector a e (x + s.correction σ a c e x) ∈ s.complementOrbit H e := by
  rw [h.mem_orbit_iff H s,add_sub_cancel_left,frameDisplacement_mem,
    s.norm_corrected σ a h.symm h.half h.idem,add_eq_left,
    s.complementVector_correction h.idem]
  rfl

end IsFrameFiltrationAt
end Langlands.Global.WeilSiegel
