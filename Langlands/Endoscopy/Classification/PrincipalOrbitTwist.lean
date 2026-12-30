import Langlands.Endoscopy.Classification.PrincipalTwist
import Langlands.Endoscopy.Classification.PrincipalRowForms

/-! # Principal orbital sums under a determinant twist -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.PrincipalData.TwistTransport
open HarmonicAnalysis MeasureTheory PrincipalCuts SimultaneousTransfer
set_option autoImplicit false
set_option maxHeartbeats 1100000
universe u v w i g r o a l
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x y : Key K}
    {L : B.PrincipalData.{u,v,w,i,g,r,o,a} x} {Q : B.PrincipalData.{u,v,w,i,g,r,o,a} y}
    {b : Multiset B.C.Block} {η : B.C.U →* ℂˣ}
    (T : L.TwistTransport.{u,v,w,i,g,r,o,a,l} Q η b)

abbrev weight := T.chart.detTwist η

theorem weight_conj (z h : L.glGroup.X) : T.weight (h⁻¹ * z * L.twist h) = T.weight z := by
  rw [map_mul, map_mul, map_inv, show T.weight (L.twist h) = T.weight h from T.invariant h,
    mul_comm (T.weight h)⁻¹, mul_assoc, inv_mul_cancel, mul_one]

/-- The weight on each twisted orbit can be taken out of the integral. -/
theorem value {p : Orbit L.glGroup L.twist} {q : Orbit Q.glGroup Q.twist}
    (h : p.Corresponds T.iso T.compatible q) (f : SchwartzBruhat Q.glGroup.X) :
    p.value (T.send f) = (T.weight p.point : ℂ) * q.value f := by
  let g := Hecke.TestFunction.pullback T.iso.toHomeomorph f
  have hg : p.value g = q.value f := h.value_eq T.measure.map_eq (fun _ ↦ rfl)
  rw [← hg]
  let _ := p.second
  have he : p.integrand (T.send f) = fun z ↦ (T.weight p.point : ℂ) * p.integrand g z := by
    funext z
    obtain ⟨k,rfl⟩ := Quotient.exists_rep z
    rw [Orbit.integrand_rep, Orbit.integrand_rep, send_apply]
    change g _ * (T.weight (k⁻¹ * p.point * L.twist k) : ℂ) = _
    rw [weight_conj, mul_comm]
  unfold Orbit.value orbital
  rw [show weightedOrbit _ _ _ _ (⇑(T.send f)) = _ from he, integral_const_mul]
  exact mul_left_comm _ _ _

variable {H H' : LocalGroup.{g}} (R : Row L.glGroup H L.twist) (S : Row Q.glGroup H' Q.twist)

/-- A comparison of the measured GL sides of two rows. The scalar is
common to the row and the determinant weight varies with the rational orbit. -/
structure RowTwist (c : ℂˣ) where
  indices : R.source ≃ S.source
  orbit : ∀ p : R.source, p.val.Corresponds T.iso T.compatible (indices p).val
  factor : ∀ p : R.source, R.factor p.val * T.weight p.val.point = c * S.factor (indices p).val

variable {T R S} {c : ℂˣ}

theorem RowTwist.glForm (U : T.RowTwist R S c) (f : SchwartzBruhat Q.glGroup.X) :
    R.glForm (T.send f) = (c : ℂ) * S.glForm f := by
  rw [Row.glForm_apply, Row.glForm_apply, ← Finset.sum_coe_sort R.source,
    ← Finset.sum_coe_sort S.source, ← Equiv.sum_comp U.indices, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [T.value (U.orbit p), ← mul_assoc, ← Units.val_mul, U.factor, Units.val_mul, mul_assoc]

end Langlands.Endoscopy.Classification.PacketTable.PrincipalData.TwistTransport
