import Langlands.Endoscopy.CoTempered.MixedPairTransport
import Langlands.Endoscopy.TwistedGL.RecoverRowMatchStatement
import Langlands.Representation.Classification.SegmentSocleDerivativesProof

/-! # The twisted Levi match of blocks carrying twisted automorphisms -/

noncomputable section

namespace Langlands.Endoscopy.CoTempered

open GeneralLinear HarmonicAnalysis NormalizedIntertwining
open Langlands.LocalFactor CommonClosure

universe u v

namespace MixedOperators

section Twist

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
  (hc : letI := (fieldData F E).topology; Continuous σ)
  {N : ℕ} {D : BlockShape N}

local notation "𝕋" => fieldData F E
local notation "𝔼" => E.asPadicField (p := p)

/-- Blocks `π` with equivalences `π_i ∘ θ ≅ π_i` have a twisted Levi match for any `w`
undoing the reversal of the blocks. -/
theorem hasTwistedLeviMatch_of_equivalences {w : Equiv.Perm (Fin D.length)}
    (hw : ∀ i, (w⁻¹ i).rev = i) (π : NormalizedIntertwining.Blocks.{u, max u v} 𝕋 D)
    (e : TwistedGL.BlockEquivalences 𝕋 D (twistedBlocks.{u,v} σ hσ hc π) π) :
    TwistedGL.HasTwistedLeviMatch.{u,v,u} 𝔼 (K := F.Carrier) σ hσ hc D π w :=
  ⟨permutedShape_reverse_eq hw, twistedBlocks.{u,v} σ hσ hc π,
    thetaBlocks_permuted_heq σ hσ hc hw π,
    ⟨Langlands.Classification.SegmentSocleDerivativesProof.blockTensorEquiv D e⟩⟩

end Twist

end MixedOperators

end Langlands.Endoscopy.CoTempered
