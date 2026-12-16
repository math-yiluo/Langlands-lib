import Langlands.Endoscopy.ECR.Example
import Mathlib.Tactic.Ring

/-! # Endoscopic character relations for the two-point example -/

namespace Langlands.Endoscopy.ECR.Example
open Packet

private lemma ambient_sum (s : A ambient.I) (f : spectrum.Test ambient.group) :
    spectrum.distribution ambient packet s f =
      (2 : ℂ)⁻¹ * (sign (ambient.family.det s) * (f.val false - f.val true) +
        1 * (f.val false + f.val true)) := by
  have hArthur : ambient.sArthur = 0 := by
    change (∑ j : Bool with Even (1 : ℕ), e j) = 0
    simp
  rw [Spectrum.distribution, hArthur, add_zero]
  change (↑(2 : ℕ) : ℂ)⁻¹ * (∑ j : Bool, packet.pairing j
      (ambient.family.centralRelations.mkQ s) * spectrum.theta ambient.group j f) = _
  rw [Fintype.sum_bool, Nat.cast_ofNat]
  rfl

private lemma at_zero (f : spectrum.Test ambient.group) :
    spectrum.distribution ambient packet 0 f = f.val false := by
  rw [ambient_sum, map_zero, AddChar.map_zero_eq_one]
  ring

private lemma at_outer (f : spectrum.Test ambient.group) :
    spectrum.distribution ambient packet outer f = f.val true := by
  have hd : ambient.family.det outer = 1 := by
    change dimParity (fun _ : Bool => 1) (e true) = 1
    simp [dimParity, e]
  have hs : sign 1 = -1 := by simp [sign]
  rw [ambient_sum, hd, hs]
  ring

private lemma connected_sum (h : spectrum.ConnectedTest ambient.group) :
    spectrum.connectedValue ambient packet h = ∑ x : Bool, h.val.val x := by
  have ht : h.val.val true = 0 := h.property true (by
    change ¬ (Kind.evenO ≠ Kind.evenO ∨ true = false)
    simp)
  rw [Spectrum.connectedValue, at_zero, Fintype.sum_bool, ht, zero_add]

private lemma trivial_sum (P : Parameter.{0,0,0,0} catalog)
    (hi : (catalog.kind P.group).index = 1) (h : spectrum.ConnectedTest P.group) :
    spectrum.connectedValue P (trivialPacket P) h = ∑ x : Bool, h.val.val x := by
  rw [Spectrum.connectedValue, Spectrum.distribution, hi]
  change (↑(1 : ℕ) : ℂ)⁻¹ * (∑ _ : Unit, 1 * (h.val.val false + h.val.val true)) = _
  simp [add_comm]

private lemma inner_ecr : ECR2Statement packet innerData := by
  intro f _ h hm
  change f.val false = ∑ x : Bool, ∑ y : Bool, h.1.val.val x * h.2.val.val y at hm
  change spectrum.connectedValue ambient packet h.1 *
    spectrum.connectedValue empty (trivialPacket empty) h.2 = _
  rw [connected_sum, trivial_sum empty rfl, at_zero, hm, Finset.sum_mul]
  simp only [Finset.mul_sum]

private lemma outer_ecr : ECR2Statement packet outerData := by
  intro f _ h hm
  change f.val true = ∑ x : Bool, ∑ y : Bool, h.1.val.val x * h.2.val.val y at hm
  change spectrum.connectedValue singleton (trivialPacket singleton) h.1 *
    spectrum.connectedValue singleton (trivialPacket singleton) h.2 = _
  rw [trivial_sum singleton rfl, trivial_sum singleton rfl, at_outer, hm, Finset.sum_mul]
  simp only [Finset.mul_sum]

private lemma independent {s : A ambient.I} {D : Endoscopic.{0,0,0,0,0,0,0,0,0} spectrum ambient s}
    (hD : ECR2Statement packet D) : IndependenceStatement D := by
  intro f hf h k hh hk
  exact (hD f hf h hh).trans (hD f hf k hk).symm

/-- The principal and both endoscopic comparisons, with independence for each split. -/
theorem finiteRelations : FiniteRelationsStatement := by
  refine ⟨?_, inner_ecr, outer_ecr, independent inner_ecr, independent outer_ecr⟩
  intro f h hm
  exact Eq.trans hm (at_zero h.val).symm

end Langlands.Endoscopy.ECR.Example
