import Langlands.Endoscopy.Generic.RegularTest
import Langlands.Endoscopy.Tempered.RegularCoefficientProof
import Langlands.Endoscopy.Tempered.WeilTransferProof

/-! # Normalization of the regular character comparison -/

namespace Langlands.Endoscopy.Generic
open Tempered

universe g h i j v w o p k l s

/-- The weighted generic sum at the distinguished orbit is one. -/
theorem regularTest : RegularTestStatement.{g,h,i,j,v,w,o,p,k,l,s} := by
  intro G _ _ _ _ _ _ _ _ μ _ H _ _ _ _ _ _ _ _ ν _ I _ J _ π σ M U χ P _ U' χ'
    A T _ d c t hdeg hstrong hmatch
  have reg := regularCoefficient μ ν π σ c t A.A A.B M A.L
    (fourierTransferFactor A.ψ A.β A.β') A.Δ A.r₀ U χ U' χ'
    A.source A.target A.transfer A.independent A.whittaker A.whittaker'
    (by
      intro r
      obtain ⟨b, hb, unique, hpair⟩ := hstrong r
      exact ⟨b, hb, unique, (hdeg r b).symm.trans (hpair 1)⟩) hmatch
  rw [A.orbit] at reg
  let D := A.forms
  have normalized := (weilTransfer.2 A.ψ A.β A.β' D.qS D.q D.Q D.q' D.Q' D.e D.e'
    D.common D.extra D.εS D.εT D.εT' D.Δw D.Δs D.Δopp D.nonsingular
    D.decomp D.decomp' D.rescale D.rescale' D.related D.whittaker D.opposite).2
    A.kottwitz.1 A.kottwitz.2
  simpa only [indicator, ite_mul, one_mul, zero_mul] using reg.trans normalized

end Langlands.Endoscopy.Generic
