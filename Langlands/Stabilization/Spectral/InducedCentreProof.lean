import Langlands.Stabilization.Spectral.InducedCentre
import Langlands.Stabilization.Spectral.InducedSliceProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedRealizationProof

/-! # Triviality of central translations on the untwisted induced space -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Spectral

/-- Realize the same right action with trivial character so the central identity
holds on the full ambient split component. -/
theorem inducedCentre : InducedCentreStatement := by
  intro F _ _ G _ _ _ D M _ _ X ρ hr z hz y
  let Γ := parabolicQuotientSubgroup F X.p X.iU X.l
  obtain ⟨⟨R, hR⟩, _, _, hm⟩ := (inducedRealization F G X).2.2 hr 1
    continuous_const Γ rfl (fun _ _ => rfl)
  let Y : X.RealizedAction 1 Γ := ⟨ρ, hr, R, hR, hm⟩
  have h := (inducedSlice X).2 Y z hz rfl y
  rw [characterTwist_apply, MonoidHom.one_apply, Circle.coe_one, one_smul] at h
  exact h

end Langlands.Stabilization.Spectral
