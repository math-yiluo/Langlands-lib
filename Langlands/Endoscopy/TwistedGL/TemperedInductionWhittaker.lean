import Langlands.Representation.Classification.LanglandsData
import Langlands.Representation.NormalizedIntertwining.Basic
import Langlands.Representation.Whittaker.EntrywiseCharacter

/-! The Whittaker line on the induced module before passing to the Langlands quotient. -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear HarmonicAnalysis NormalizedIntertwining Whittaker

universe uF uV

/-- The normalized product of arbitrary complex determinant twists of irreducible
tempered blocks has a nonzero spanning Whittaker functional. -/
def TemperedInductionWhittakerStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    {N : ℕ}, 0 < N → ∀ (D : BlockShape N) (π : Blocks.{uF,uV} F.canonicalTopologicalData D)
      (s : Fin D.length → ℂ),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧
        F.canonicalTopologicalData.IsTempered (π i).representation) →
    letI := F.canonicalTopologicalData.topology
    let I := (induced F.canonicalTopologicalData D π s).representation
    let U := upperUnipotent N F.Carrier
    let χ := entrywiseCharacter ψ.complex N
    ∃ Ω : functionals U χ I, Ω ≠ 0 ∧ ∀ ℓ : functionals U χ I, ∃ a : ℂ, ℓ = a • Ω

end Langlands.Endoscopy.TwistedGL
