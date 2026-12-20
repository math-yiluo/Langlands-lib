import Langlands.Endoscopy.Generic.IsometryChart
import Langlands.Endoscopy.Generic.CayleyVolumeProof
import Mathlib.Tactic.NoncommRing

/-! # Cayley correspondence for simultaneous isometries -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.Generic
namespace Cayley

variable {A : Type} [NormedRing A]

private def direct (x : A) := (1 + x) * Ring.inverse (1 - x)
private def back (z : A) := Ring.inverse (z + 1) * (z - 1)

private theorem relation {x z : A} : z * (1 - x) = 1 + x ↔ (z + 1) * x = z - 1 := by
  rw [mul_sub, mul_one, sub_eq_iff_eq_add, add_mul, one_mul, eq_sub_iff_add_eq]
  constructor
  · intro h
    exact (show z * x + x + 1 = 1 + x + z * x by abel).trans h.symm
  · intro h
    exact h.symm.trans (by abel)

private theorem product {x z : A} (h : z * (1 - x) = 1 + x) :
    (z + 1) * (1 - x) = 1 + 1 := by
  rw [add_mul, h, one_mul]
  abel

private theorem direct_spec {x : A} (h2 : IsUnit (1 + 1 : A)) (h : IsUnit (1 - x)) :
    direct x * (1 - x) = 1 + x ∧ IsUnit (direct x + 1) ∧ back (direct x) = x := by
  have he : direct x * (1 - x) = 1 + x := Ring.inverse_mul_cancel_right _ _ h
  have hu : IsUnit (direct x + 1) := by
    apply (Units.isUnit_mul_units _ h.unit).mp
    change IsUnit ((direct x + 1) * (1 - x))
    rwa [product he]
  exact ⟨he, hu, by rw [back, ← relation.mp he, Ring.inverse_mul_cancel_left _ _ hu]⟩

private theorem back_spec {z : A} (h2 : IsUnit (1 + 1 : A)) (h : IsUnit (z + 1)) :
    z * (1 - back z) = 1 + back z ∧ IsUnit (1 - back z) ∧ direct (back z) = z := by
  have he : z * (1 - back z) = 1 + back z := relation.mpr (Ring.mul_inverse_cancel_left _ _ h)
  have hu : IsUnit (1 - back z) := by
    apply (Units.isUnit_units_mul h.unit _).mp
    change IsUnit ((z + 1) * (1 - back z))
    rwa [product he]
  exact ⟨he, hu, by rw [direct, ← he, Ring.mul_inverse_cancel_right _ _ hu]⟩

private theorem isometry_iff (σ : A →+ A) (h1 : σ 1 = 1)
    (hm : ∀ a c, σ (a * c) = σ c * σ a) (h2 : IsUnit (1 + 1 : A))
    {x z : A} (hu : IsUnit (1 - x)) (h : z * (1 - x) = 1 + x) (b : A) :
    σ z * b * z = b ↔ σ x * b + b * x = 0 := by
  have hs : IsUnit (σ (1 - x)) := by
    refine ⟨⟨σ (1 - x), σ (Ring.inverse (1 - x)), ?_, ?_⟩, rfl⟩
    · rw [← hm, Ring.inverse_mul_cancel _ hu, h1]
    · rw [← hm, Ring.mul_inverse_cancel _ hu, h1]
  rw [← hu.mul_left_inj, ← hs.mul_right_inj]
  have he : σ (1 - x) * (σ z * b * z * (1 - x)) = σ (1 + x) * b * (1 + x) := by
    rw [mul_assoc (σ z * b) z, h, ← mul_assoc, ← mul_assoc, ← hm, h]
  rw [he, ← mul_assoc, map_add, map_sub, h1, ← sub_eq_zero,
    show (1 + σ x) * b * (1 + x) - (1 - σ x) * b * (1 - x) =
      (1 + 1) * (σ x * b + b * x) by noncomm_ring]
  simpa only [mul_zero] using h2.mul_right_inj (b := σ x * b + b * x) (c := 0)

variable [CompleteSpace A]

private theorem direct_cont {x : A} (h : IsUnit (1 - x)) : ContinuousAt direct x := by
  have hi : ContinuousAt Ring.inverse (1 - x) := NormedRing.inverse_continuousAt h.unit
  exact (continuousAt_const.add continuousAt_id).mul
    (hi.comp (f := fun y => 1 - y) (x := x) (continuousAt_const.sub continuousAt_id))

private theorem back_cont {z : A} (h : IsUnit (z + 1)) : ContinuousAt back z := by
  have hi : ContinuousAt Ring.inverse (z + 1) := NormedRing.inverse_continuousAt h.unit
  exact (hi.comp (f := fun y => y + 1) (x := z) (continuousAt_id.add continuousAt_const)).mul
    (continuousAt_id.sub continuousAt_const)

end Cayley

open Cayley

/-- Cayley coordinates on the common solution set of the isometry equations. -/
theorem isometryChart : IsometryChartStatement := by
  intro F _ _ V _ _ _ _ A _ _ _ G _ _ _ _ _ ι b σ ρ i p h1 hm hr hp hρ hi
  have h2 : IsUnit (1 + 1 : A) := by
    simpa using (show IsUnit (1 + 1 : F) from isUnit_iff_ne_zero.mpr (by norm_num)).map
      (algebraMap F A)
  obtain ⟨U, hU, ho, hU1⟩ := eventually_nhds_iff.mp hρ
  let C := fun x : V => direct (i x)
  let D := fun g : G => back (ρ g)
  let S := {x : V | IsUnit (1 - i x)} ∩ C ⁻¹' U
  let T := {g : G | IsUnit (ρ g + 1)} ∩ ρ ⁻¹' U
  let f := fun x => Function.invFun ρ (C x)
  let d := fun g => p (D g)
  have hC : ContinuousOn C {x : V | IsUnit (1 - i x)} := by
    intro x hx
    exact ((direct_cont hx).comp (f := i) (x := x) i.continuous.continuousAt).continuousWithinAt
  have hD : ContinuousOn D T := by
    intro g hg
    exact ((back_cont hg.1).comp (f := ρ) (x := g) hr.continuous.continuousAt).continuousWithinAt
  have hS : IsOpen S := hC.isOpen_inter_preimage
    (Units.isOpen.preimage (continuous_const.sub i.continuous)) ho
  have hT : IsOpen T := (Units.isOpen.preimage (hr.continuous.add continuous_const)).inter
    (ho.preimage hr.continuous)
  have h0 : (0 : V) ∈ S := by
    refine ⟨by simp, ?_⟩
    change C 0 ∈ U
    simpa [C, direct] using hU1
  have hf (x : V) (hx : x ∈ S) : ρ (f x) = C x := by
    apply Function.invFun_eq
    apply (hU (C x) hx.2).mpr
    intro j
    exact (isometry_iff σ h1 hm h2 hx.1 (direct_spec h2 hx.1).1 (b j)).mpr
      ((hi (i x)).mp ⟨x, rfl⟩ j)
  have hd (g : G) (hg : g ∈ T) : i (d g) = D g := by
    have hdg := back_spec h2 hg.1
    have hrange : D g ∈ Set.range i := by
      apply (hi (D g)).mpr
      intro j
      exact (isometry_iff σ h1 hm h2 hdg.2.1 hdg.1 (b j)).mp
        ((hU (ρ g) hg.2).mp ⟨g, rfl⟩ j)
    obtain ⟨x, hx⟩ := hrange
    rw [show d g = p (D g) from rfl, ← hx, hp x]
  have hft (x : V) (hx : x ∈ S) : f x ∈ T := by
    change IsUnit (ρ (f x) + 1) ∧ ρ (f x) ∈ U
    rw [hf x hx]
    exact ⟨(direct_spec h2 hx.1).2.1, hx.2⟩
  have hds (g : G) (hg : g ∈ T) : d g ∈ S := by
    change IsUnit (1 - i (d g)) ∧ direct (i (d g)) ∈ U
    rw [hd g hg, show D g = back (ρ g) from rfl, (back_spec h2 hg.1).2.2]
    exact ⟨(back_spec h2 hg.1).2.1, hg.2⟩
  let e : OpenPartialHomeomorph V G := {
    toFun := f
    invFun := d
    source := S
    target := T
    map_source' := fun {x} => hft x
    map_target' := fun {g} => hds g
    left_inv' := by
      intro x hx
      change p (back (ρ (f x))) = x
      rw [hf x hx, show C x = direct (i x) from rfl, (direct_spec h2 hx.1).2.2, hp x]
    right_inv' := by
      intro g hg
      apply hr.injective
      rw [hf _ (hds g hg), show C (d g) = direct (i (d g)) from rfl, hd g hg]
      exact (back_spec h2 hg.1).2.2
    open_source := hS
    open_target := hT
    continuousOn_toFun := hr.continuousOn_iff.mpr
      ((hC.mono Set.inter_subset_left).congr fun x hx => hf x hx)
    continuousOn_invFun := p.continuous.comp_continuousOn hD }
  have he : e 0 = 1 := by
    apply hr.injective
    change ρ (f 0) = ρ 1
    rw [hf 0 h0, map_one]
    simp [C, direct]
  have hrel : ∀ᶠ x in 𝓝 (0 : V), ρ (e x) * (1 - i x) = 1 + i x := by
    filter_upwards [hS.eventually_mem h0] with x hx
    change ρ (f x) * (1 - i x) = 1 + i x
    rw [hf x hx]
    exact (direct_spec h2 hx.1).1
  exact ⟨e, h0, he, cayleyVolume ρ i p e hp h0 he hrel, hrel⟩

end Langlands.Endoscopy.Generic
