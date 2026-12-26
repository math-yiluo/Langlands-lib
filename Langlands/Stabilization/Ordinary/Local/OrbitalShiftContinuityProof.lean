import Langlands.Stabilization.Ordinary.Local.OrbitalShiftContinuity
import Langlands.Stabilization.Ordinary.Local.OrbitalTranslateBoundProof
import Langlands.Stabilization.Ordinary.Local.LocalTestNonvanishingProof

/-! # Domination separately on the nonzero components -/

noncomputable section
open Filter Topology MeasureTheory Langlands.Global Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

namespace OrbitalShiftContinuity

variable {F : Type} [Field F] [NumberField F] {v : Place F} {H : LocalTestData v}

private def single (H : LocalTestData v) (i : H.I) : LocalTestData v where
  I := Unit
  inhabited := inferInstance
  finite := inferInstance
  C _ := H.C i
  Z := H.Z
  embed _ := H.embed i
  central _ := H.central i
  χ := H.χ
  K _ := H.K i
  compact _ := H.compact i
  maximal e _ := H.maximal e i

private def measures (m : H.Measures) (i : H.I) : (single H i).Measures where
  topological _ := m.topological i
  countable _ := m.countable i
  dg _ := m.dg i
  haar _ := m.haar i
  rightInv _ := m.rightInv i
  orbit _ := m.orbit i

private theorem converges (m : H.Measures) (hc : m.Converges) (i : H.I) :
    (measures m i).Converges := by
  classical
  intro j a u
  let f : H.Test := Function.update 0 i (u j)
  have he : f i = u j := Function.update_self ..
  have h := hc i a f
  change Integrable ((H.ordinary i).orbitFunction a.val (f i).val) (m.quotient i a) at h
  rw [he] at h
  exact h

end OrbitalShiftContinuity

open OrbitalShiftContinuity in
theorem orbitalShiftContinuity : OrbitalShiftContinuityStatement := by
  intro F _ _ v H m hc i a f
  by_cases h : ∃ x, H.eval i x f ≠ 0
  · obtain ⟨x, hx⟩ := h
    let B := single H i
    have he : ∀ j (y : (B.C j).points), ∃ u : B.Test, B.eval j y u ≠ 0 := by
      intro j y
      obtain ⟨g, hg⟩ := localTestNonvanishing F v H i x y f hx
      exact ⟨fun _ => g i, hg⟩
    exact (orbitalTranslateBound F v B (measures m i) ((localTestRegularity F).1 v B) he).2
      (converges m hc i) () a (fun _ => f i)
  · push Not at h
    apply tendsto_const_nhds.congr'
    filter_upwards with z
    unfold shiftedIntegral
    congr 1
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      change H.eval i (1 * (x⁻¹ * a.val * x)) f = H.eval i (z * (x⁻¹ * a.val * x)) f
      rw [h, h]

end Langlands.Stabilization.Ordinary.Local
