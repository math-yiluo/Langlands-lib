import Langlands.Global.HermitianDualGram
import Langlands.Global.HermitianScaledOrder
import Langlands.Global.HermitianPlaneOrbit

/-! # Congruence subgroups on a diagonal space extended by a plane -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Langlands.Shimura Set
namespace Langlands.Global.WeilSiegel

variable {R D ι : Type} [CommRing R] [Ring D] [Algebra R D]
local notation "V" => ((ι → D) × D × D)
local notation "W" => (Option ι → Option ι → D)

/-- Coordinatewise membership in an additive subgroup. -/
def planeGrid (ι : Type) (I : AddSubgroup D) : AddSubgroup ((ι → D) × D × D) where
  carrier := {v | (∀ i, v.1 i ∈ I) ∧ v.2.1 ∈ I ∧ v.2.2 ∈ I}
  zero_mem' := ⟨fun _ => I.zero_mem,I.zero_mem,I.zero_mem⟩
  add_mem' := fun hx hy => ⟨fun i => I.add_mem (hx.1 i) (hy.1 i),
    I.add_mem hx.2.1 hy.2.1,I.add_mem hx.2.2 hy.2.2⟩
  neg_mem' := fun hx => ⟨fun i => I.neg_mem (hx.1 i),I.neg_mem hx.2.1,I.neg_mem hx.2.2⟩

/-- The test lattice is dual to the integral coordinate lattice. -/
def planeWindow (c : ι → D) (O : Subring D) : Set V :=
  {v | (∀ i, c i * v.1 i ∈ O) ∧ v.2.1 ∈ O ∧ v.2.2 ∈ O}

variable {O : Subring D} {n m : ℕ} {c u : ι → D} {J : AddSubgroup (Option ι → Option ι → D)}

theorem frameScaledOrder_le {x : D} (hx : x ∈ frameScaledOrder O n) : x ∈ O := by
  obtain ⟨t,ht,rfl⟩ := mem_frameScaledOrder.mp hx
  exact O.toAddSubgroup.nsmul_mem ht n

theorem frameScaledOrder_mul_mem {x y : D} (hx : x ∈ O) (hy : y ∈ frameScaledOrder O n) :
    x*y ∈ frameScaledOrder O n := by
  obtain ⟨z,hz,rfl⟩ := mem_frameScaledOrder.mp hy
  exact mem_frameScaledOrder.mpr ⟨x*z,O.mul_mem hx hz,(mul_smul_comm _ _ _).symm⟩

theorem exists_planeGrid_div {v : V} (hv : v ∈ planeGrid ι (frameScaledOrder O n)) :
    ∃ w ∈ planeGrid ι O.toAddSubgroup, n • w = v := by
  choose x hx he using fun i => mem_frameScaledOrder.mp (hv.1 i)
  obtain ⟨y,hy,he'⟩ := mem_frameScaledOrder.mp hv.2.1
  obtain ⟨z,hz,he''⟩ := mem_frameScaledOrder.mp hv.2.2
  exact ⟨(x,y,z),⟨hx,hy,hz⟩,Prod.ext (funext he) (Prod.ext he' he'')⟩

variable [Fintype ι] {σ : AlgebraInvolution R D}
local notation "G" => pairingIsometries R (extendedFramePair σ c)
local notation "I" => frameScaledOrder O n

/-- The smaller matrix lattice is between the square of the scalar level
and the scalar level, entry by entry. -/
structure IsPlaneCongruenceLevel (σ : AlgebraInvolution R D) (c u : ι → D) (O : Subring D)
    (n : ℕ) (J : AddSubgroup (Option ι → Option ι → D)) : Prop where
  stable : ∀ {x}, x ∈ O → σ x ∈ O
  integral : ∀ i, c i ∈ O
  inverse : ∀ i, c i * u i = 1
  upper : ∀ {A}, A ∈ J → ∀ i j, A i j ∈ frameScaledOrder O n
  lower : ∀ {A}, (∀ i j, A i j ∈ frameScaledOrder O (n*n)) → A ∈ J

/-- Displacement as an additive map. -/
def planeMovement (g : G) : V →+ V := g.val.toLinearMap.toAddMonoidHom - AddMonoidHom.id _

theorem planeMovement_apply (g : G) (v : V) : planeMovement g v = g.val v - v := rfl

variable [DecidableEq ι]
/-- The part of the displacement seen by the weighted line charts. -/
def planeCongruenceBlock (u : ι → D) (g : G) : W :=
  fun i j => planeRead (planeMovement g (planeTest u (Pi.single j 1))) i

/-- Test all integral dual inputs and also require the selected block
to lie in the specified additive subgroup. -/
def HasPlaneCongruence (u : ι → D) (O : Subring D) (n : ℕ) (J : AddSubgroup W) (g : G) : Prop :=
  MapsTo (planeMovement g) (planeWindow c O) (planeGrid ι (frameScaledOrder O n)) ∧
  planeCongruenceBlock u g ∈ J

namespace IsPlaneCongruenceLevel
variable (H : IsPlaneCongruenceLevel σ c u O n J)
include H

omit [Fintype ι] [DecidableEq ι] in
theorem grid_subset : (planeGrid ι O.toAddSubgroup : Set V) ⊆ planeWindow c O :=
  fun _ hx => ⟨fun i => O.mul_mem (H.integral i) (hx.1 i),hx.2⟩

omit [Fintype ι] in
theorem test (j : Option ι) : planeTest u (Pi.single j 1) ∈ planeWindow c O := by
  simp only [planeWindow,planeTest,mem_ofPred_eq,← mul_assoc,H.inverse,one_mul]
  exact ⟨fun i => by simp [Pi.single_apply]; split <;> simp,O.zero_mem,
    by simp [Pi.single_apply]; split <;> simp⟩

theorem error {g : G} (hg : HasPlaneCongruence u O n J g) {v : V} (hv : v ∈ planeGrid ι I) :
    planeMovement g v ∈ planeGrid ι (frameScaledOrder O (n*n)) := by
  obtain ⟨w,hw,rfl⟩ := exists_planeGrid_div hv
  rw [map_nsmul]
  have hs {x : D} (hx : x ∈ I) : n • x ∈ frameScaledOrder O (n*n) := by
    obtain ⟨z,hz,rfl⟩ := mem_frameScaledOrder.mp hx
    exact mem_frameScaledOrder.mpr ⟨z,hz,mul_smul n n z⟩
  have he := hg.1 (H.grid_subset hw)
  exact ⟨fun i => hs (he.1 i),hs he.2.1,hs he.2.2⟩

theorem comp {g h : G} (hg : HasPlaneCongruence u O n J g) (hh : HasPlaneCongruence u O n J h) :
    HasPlaneCongruence u O n J (g*h) := by
  have he (v : V) : planeMovement (g*h) v = planeMovement g (h.val v) + planeMovement h v :=
    (sub_add_sub_cancel (g.val (h.val v)) (h.val v) v).symm
  constructor
  · intro v hv
    have hw := hh.1 hv
    have ht : h.val v ∈ planeWindow c O := by
      have hs : planeMovement h v ∈ planeGrid ι O.toAddSubgroup :=
        ⟨fun i => frameScaledOrder_le (hw.1 i),frameScaledOrder_le hw.2.1,frameScaledOrder_le hw.2.2⟩
      have hz := H.grid_subset hs
      rw [← sub_add_cancel (h.val v) v]
      change planeMovement h v + v ∈ planeWindow c O
      exact ⟨fun i => by change c i * (_ + _) ∈ O; rw [mul_add]; exact O.add_mem (hz.1 i) (hv.1 i),
        O.add_mem hz.2.1 hv.2.1,O.add_mem hz.2.2 hv.2.2⟩
    rw [he]
    exact (planeGrid ι I).add_mem (hg.1 ht) hw
  · suffices planeCongruenceBlock u (g*h) - (planeCongruenceBlock u g + planeCongruenceBlock u h) ∈ J by
      simpa only [sub_add_cancel] using J.add_mem this (J.add_mem hg.2 hh.2)
    apply H.lower
    intro i j
    let v := planeTest u (Pi.single j 1)
    have hz := H.error hg (hh.1 (H.test j))
    have hm : planeMovement (g*h) v - (planeMovement g v + planeMovement h v) =
        planeMovement g (planeMovement h v) := by
      rw [he,show planeMovement h v = h.val v - v from rfl,map_sub]; abel
    have hs : planeMovement (g*h) v - (planeMovement g v + planeMovement h v) ∈
        planeGrid ι (frameScaledOrder O (n*n)) := hm.symm ▸ hz
    cases i with
    | none => exact hs.2.1
    | some i => exact hs.1 i

/-- Congruence in both directions, so that no extra adjoint hypothesis
on the smaller lattice is necessary. -/
def subgroup : Subgroup G where
  carrier := {g | HasPlaneCongruence u O n J g ∧ HasPlaneCongruence u O n J g⁻¹}
  one_mem' := by
    have ho : HasPlaneCongruence u O n J (1 : G) := by
      have he (x : V) : planeMovement (1 : G) x = 0 := sub_self x
      constructor
      · intro x _; rw [he]; exact (planeGrid ι I).zero_mem
      · have hz : planeCongruenceBlock u (1 : G) = 0 := by
          funext i j; rw [planeCongruenceBlock,he]; cases i <;> rfl
        rw [hz]; exact J.zero_mem
    exact ⟨ho,by rwa [inv_one]⟩
  mul_mem' := fun hg hh => ⟨H.comp hg.1 hh.1,by rw [mul_inv_rev]; exact H.comp hh.2 hg.2⟩
  inv_mem' := fun hg => ⟨hg.2,by rw [inv_inv]; exact hg.1⟩

end IsPlaneCongruenceLevel
end Langlands.Global.WeilSiegel
