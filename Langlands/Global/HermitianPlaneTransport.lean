import Langlands.Global.HermitianPlaneShift
import Langlands.Global.HermitianExtendedLevi
import Langlands.Global.HermitianAxisLevel

/-! # Transport of plane orbits by a unit and a translation -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Langlands.Shimura Set MeasureTheory MeasureTheory.Measure
namespace Langlands.Global.WeilSiegel

variable {D ι : Type} [Ring D] {O : Subring D} {n : ℕ} {t : Dˣ}
local notation "V" => ((ι → D) × D × D)
local notation "I" => frameScaledOrder O n

/-- The unit and its inverse reduce to one at the scalar level. -/
structure IsPlaneLevelUnit (O : Subring D) (n : ℕ) (t : Dˣ) : Prop where
  val : (t:D) - 1 ∈ frameScaledOrder O n
  inv : (↑t⁻¹:D) - 1 ∈ frameScaledOrder O n

/-- Integral vectors with middle coordinate congruent to one. -/
def planePivotRegion (ι : Type) (O : Subring D) (n : ℕ) : Set ((ι → D) × D × D) :=
  {v | v ∈ planeGrid ι O.toAddSubgroup ∧ v.2.1 - 1 ∈ frameScaledOrder O n}

/-- The right factor first changes the level by congruence. The shift then
adds a prescribed trace on the summand with an invertible pivot. -/
def planeLevelTransport (t : Dˣ) (φ : D → D) (a : D) : V → V := planeShift φ a ∘ planeRight (t:D)

namespace IsPlaneLevelUnit
variable (ht : IsPlaneLevelUnit O n t)
include ht

theorem symm : IsPlaneLevelUnit O n t⁻¹ := ⟨ht.inv,by rw [inv_inv]; exact ht.val⟩

theorem integral : (t:D) ∈ O := by simpa using O.add_mem (frameScaledOrder_le ht.val) O.one_mem

theorem grid : MapsTo (planeRight (ι := ι) (t:D)) (planeGrid ι O.toAddSubgroup)
    (planeGrid ι O.toAddSubgroup) := fun _ hx =>
  ⟨fun i => O.mul_mem (hx.1 i) ht.integral,O.mul_mem hx.2.1 ht.integral,O.mul_mem hx.2.2 ht.integral⟩

theorem region : MapsTo (planeRight (ι := ι) (t:D)) (planePivotRegion ι O n) (planePivotRegion ι O n) := by
  intro v hv
  refine ⟨ht.grid hv.1,?_⟩
  change v.2.1 * (t:D) - 1 ∈ I
  simpa only [sub_mul,one_mul,sub_add_sub_cancel] using
    (I).add_mem (mul_mem_frameScaledOrder hv.2 ht.integral) ht.val

theorem preimage_region : planeRight (t:D) ⁻¹' planePivotRegion ι O n = planePivotRegion ι O n := by
  ext x
  refine ⟨fun hx => ?_,fun hx => ht.region hx⟩
  have hy := ht.symm.region hx
  rwa [← planeRight_mul,t.mul_inv,show planeRight (1:D) x = x by simp [planeRight]] at hy

end IsPlaneLevelUnit

section Topology
variable [TopologicalSpace D] [IsTopologicalRing D]

omit [TopologicalSpace D] [IsTopologicalRing D] in
theorem planeGrid_set (ι : Type) (L : AddSubgroup D) : (planeGrid ι L : Set ((ι → D) × D × D)) =
    (univ.pi fun _ : ι => (L : Set D)) ×ˢ ((L : Set D) ×ˢ (L : Set D)) := by
  ext x
  simp [planeGrid,Set.mem_pi]

omit [IsTopologicalRing D] in
theorem isCompact_planeGrid (ι : Type) {L : AddSubgroup D} (hc : IsCompact (L : Set D)) :
    IsCompact (planeGrid ι L : Set ((ι → D) × D × D)) := by
  rw [planeGrid_set]
  exact (isCompact_univ_pi fun _ => hc).prod (hc.prod hc)

variable [Fintype ι]

omit [IsTopologicalRing D] in
theorem isOpen_planeGrid (ι : Type) [Fintype ι] {L : AddSubgroup D} (ho : IsOpen (L : Set D)) :
    IsOpen (planeGrid ι L : Set ((ι → D) × D × D)) := by
  rw [planeGrid_set]
  exact (isOpen_set_pi finite_univ fun _ _ => ho).prod (ho.prod ho)

theorem isOpen_planePivotRegion (ι : Type) [Fintype ι] (ho : IsOpen (O : Set D)) (hi : IsOpen (I : Set D)) :
    IsOpen (planePivotRegion ι O n) :=
  (isOpen_planeGrid ι (L := O.toAddSubgroup) ho).inter
    (hi.preimage (by fun_prop : Continuous (fun x : (ι → D) × D × D => x.2.1 - 1)))

omit [Fintype ι] in
theorem continuous_planeLevelTransport {φ : D → D} (hφ : Continuous φ) (t : Dˣ) (a : D) :
    Continuous (planeLevelTransport (ι := ι) t φ a) :=
  (continuous_planeShift hφ a).comp (by unfold planeRight; fun_prop)

variable [T2Space D]

theorem isCompact_planePivotRegion (ι : Type) (hc : IsCompact (O : Set D)) (hi : IsCompact (I : Set D)) :
    IsCompact (planePivotRegion ι O n) :=
  (isCompact_planeGrid ι (L := O.toAddSubgroup) hc).inter_right
    (hi.isClosed.preimage (by fun_prop : Continuous (fun x : (ι → D) × D × D => x.2.1 - 1)))

variable [LocallyCompactSpace D] [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]

theorem IsPlaneLevelUnit.measurePreserving (ht : IsPlaneLevelUnit O n t)
    (hc : IsCompact (O : Set D)) (ho : IsOpen (O : Set D))
    {φ : D → D} (hφ : Continuous φ) (a : D) (μ : Measure V) [μ.IsAddHaarMeasure] :
    MeasurePreserving (planeLevelTransport t φ a) μ μ := by
  let F : V ≃ₜ+ V := {
    toAddEquiv := planeRightEquiv t
    continuous_toFun := by change Continuous (planeRight (ι := ι) (t:D)); unfold planeRight; fun_prop
    continuous_invFun := by change Continuous (planeRight (ι := ι) (↑t⁻¹:D)); unfold planeRight; fun_prop }
  have hb : BijOn F (planeGrid ι O.toAddSubgroup) (planeGrid ι O.toAddSubgroup) :=
    ⟨ht.grid,F.injective.injOn,fun x hx => ⟨F.symm x,ht.symm.grid hx,F.apply_symm_apply _⟩⟩
  have hp := measurePreserving_of_bijOn_compactOpen μ F (isCompact_planeGrid ι hc)
    (isOpen_planeGrid ι ho) ⟨0,(planeGrid ι O.toAddSubgroup).zero_mem⟩ hb
  exact (measurePreserving_planeShift hφ a μ).comp hp
end Topology

variable {R : Type} [CommRing R] [Algebra R D] {σ : AlgebraInvolution R D} {e : R} {φ : D → D}
    {a b d : D} {c u : ι → D} {J : AddSubgroup (Option ι → Option ι → D)}

theorem IsPlaneReciprocal.region (h : IsPlaneReciprocal σ e (frameScaledOrder O n) φ) (ha : a ∈ O) :
    MapsTo (planeShift φ a) (planePivotRegion ι O n) (planePivotRegion ι O n) := by
  intro v hv
  have hφ : φ v.2.1 ∈ O := by simpa using O.add_mem (frameScaledOrder_le (h _ hv.2).1) O.one_mem
  exact ⟨⟨hv.1.1,hv.1.2.1,O.add_mem (O.mul_mem hφ ha) hv.1.2.2⟩,hv.2⟩

theorem IsPlaneReciprocal.transport_preimage (h : IsPlaneReciprocal σ e (frameScaledOrder O n) φ)
    (ht : IsPlaneLevelUnit O n t) (ha : a ∈ O) :
    planeLevelTransport t φ a ⁻¹' planePivotRegion ι O n = planePivotRegion ι O n := by
  have he : planeShift φ a ⁻¹' planePivotRegion ι O n = planePivotRegion ι O n := by
    ext x
    refine ⟨fun hx => ?_,fun hx => h.region ha hx⟩
    have hy := h.region (O.neg_mem ha) hx
    rwa [planeShift_cancel] at hy
  rw [planeLevelTransport,preimage_comp,he,ht.preimage_region]

variable [Fintype ι]
local notation "G" => pairingIsometries R (extendedFramePair σ c)
local notation "Q" => extendedFramePair σ c
local notation "tw" => σ (t:D) * b * (t:D)

theorem IsPlaneReciprocal.transport_value (h : IsPlaneReciprocal σ e (frameScaledOrder O n) φ)
    (ht : IsPlaneLevelUnit O n t) (ha : e • a = a) {v : V} (hv : v ∈ planePivotRegion ι O n) :
    Q (planeLevelTransport t φ a v) (planeLevelTransport t φ a v) = σ (t:D) * Q v v * (t:D) + (a + σ a) := by
  rw [planeLevelTransport,Function.comp_apply,h.shift_value c ha _ (ht.region hv).2,
    extendedFramePair_right_right,extendedFramePair_right_left]

namespace IsPlaneCongruenceLevel
variable [DecidableEq ι] (H : IsPlaneCongruenceLevel σ c u O n J)
include H

theorem orbit_subset_region (hb : b ∈ O) : H.orbit b ⊆ planePivotRegion ι O n := by
  intro v hv
  have hx := H.orbit_sub hb hv
  have hs : v - planeLevelVector σ b ∈ planeGrid ι O.toAddSubgroup :=
    ⟨fun i => frameScaledOrder_le (hx.1 i),frameScaledOrder_le hx.2.1,frameScaledOrder_le hx.2.2⟩
  have hy : planeLevelVector (ι := ι) σ b ∈ planeGrid ι O.toAddSubgroup :=
    ⟨fun _ => O.zero_mem,O.one_mem,O.neg_mem (H.stable hb)⟩
  exact ⟨by simpa only [sub_add_cancel] using (planeGrid ι O.toAddSubgroup).add_mem hs hy,hx.2.1⟩

omit [Fintype ι] [DecidableEq ι] in
theorem integral_twist (ht : IsPlaneLevelUnit O n t) (hb : b ∈ O) : tw ∈ O :=
  O.mul_mem (O.mul_mem (H.stable ht.integral) hb) ht.integral

variable (hu : ∀ i, IsUnit (c i))
include hu

theorem right_maps (ht : IsPlaneLevelUnit O n t) (b : D) :
    MapsTo (planeRight (t:D)) (H.orbit b) (H.orbit (σ (t:D) * b * (t:D))) := by
  rintro _ ⟨g,hg,rfl⟩
  refine ⟨g * planeScale σ c t,H.subgroup.mul_mem hg (H.scale_mem t ht.val ht.inv),?_⟩
  change g.val ((planeScale σ c t).val (planeLevelVector σ (σ (t:D) * b * (t:D)))) =
    planeRight (t:D) (g.val (planeLevelVector σ b))
  rw [← planeIsometry_right σ c hu,planeScale_apply]
  congr 1
  simp only [planeLevelVector,planeRight,σ.apply_mul,σ.apply_apply,mul_neg,
    neg_mul,mul_one,one_mul,Pi.zero_apply,zero_mul,← mul_assoc,
    show σ (↑t⁻¹:D) * σ (t:D) = 1 by rw [← σ.apply_mul,t.mul_inv,σ.apply_one]]
  rfl

theorem right_preimage (ht : IsPlaneLevelUnit O n t) (b : D) :
    planeRight (t:D) ⁻¹' H.orbit (σ (t:D) * b * (t:D)) = H.orbit b := by
  ext x
  refine ⟨fun hx => ?_,fun hx => H.right_maps hu ht b hx⟩
  have hy := H.right_maps hu ht.symm (σ (t:D) * b * (t:D)) hx
  rw [← planeRight_mul,t.mul_inv,show planeRight (1:D) x = x by simp [planeRight]] at hy
  rw [← mul_assoc,← mul_assoc,← σ.apply_mul,t.mul_inv,σ.apply_one,one_mul,
    mul_assoc,t.mul_inv,mul_one] at hy
  exact hy

theorem transport_preimage (hc : ∀ i, σ (c i) = c i) (he : HasPlanePivot e I)
    (hφ : IsPlaneReciprocal σ e (frameScaledOrder O n) φ) (ht : IsPlaneLevelUnit O n t)
    (hb : b ∈ O) (hd : d ∈ O) (hbd : e • (tw - d) = tw - d) :
    planeLevelTransport t φ (σ (tw - d)) ⁻¹' H.orbit d = H.orbit b := by
  rw [planeLevelTransport,preimage_comp,H.shift_preimage hc he hφ (H.integral_twist ht hb) hd hbd,
    H.right_preimage hu ht]

end IsPlaneCongruenceLevel
end Langlands.Global.WeilSiegel
