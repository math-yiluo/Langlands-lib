import Langlands.Endoscopy.Tempered.SelfMapFixesGenericStatement
import Langlands.Endoscopy.Tempered.FixesGenericOfWhittakerProof

/-! # Proof that the paired operator fixes the generic summand

Combine `Langlands.Endoscopy.GenericIntertwining.Lift.selfMap_preserves`
with `Langlands.Endoscopy.Tempered.fixesGenericOfWhittaker`.
-/

namespace Langlands.Endoscopy.Tempered
open Whittaker GenericIntertwining

universe g v j s i

/-- The extended operators fix every generic summand. -/
theorem selfMapFixesGeneric : SelfMapFixesGenericStatement.{g, v, j, s, i} := by
  intro G _ _ _ _ J V _ _ P w π R A D U χ hdim hpres
  refine fixesGenericOfWhittaker.{g, max g v, s, j, i}
    (fun b => w.selfMap (π b) (R b) (A b)) D U χ hdim ?_
  intro b hb
  obtain ⟨Ω, Ωw, hΩ, hR, he⟩ := hpres b hb
  exact ⟨Ω, hΩ, w.selfMap_preserves (π b) (R b) (A b) Ω Ωw hR he⟩

end Langlands.Endoscopy.Tempered
