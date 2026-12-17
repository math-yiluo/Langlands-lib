import Langlands.Representation.Classification.CanonicalConstituents
import Langlands.Representation.Classification.LanglandsData
import Langlands.Representation.NormalizedIntertwining.Basic

/-! # Irreducible heads for the two exponent orders of the GL standard module -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Classification NormalizedIntertwining

universe uF uV

/-- A decreasing list of tempered blocks has an irreducible head, allowing ties.
For strictly decreasing real exponents the head is the image of any nonzero
intertwiner to the reversed product. -/
def TemperedStandardHeadStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData)
    {N : ℕ}, 0 < N → ∀ (D : BlockShape N) (π : Blocks.{uF, max uF uV} T D)
      (v : Fin D.length → ℝ),
    (∀ i, letI := T.topology
      Representation.IsIrreducible (π i).representation ∧ T.IsTempered (π i).representation) →
    Antitone v →
    letI := T.topology
    let X := T.twistedProductInduced D π v
    let Y := T.twistedProductInduced (permutedShape D Fin.revPerm)
      (permutedBlocks Fin.revPerm π) (fun i => v (Fin.revPerm⁻¹ i))
    HasIrreducibleHead X.representation ∧
      (StrictAnti v → ∀ A : X.representation.IntertwiningMap Y.representation, A ≠ 0 →
        IsIrreducibleHead X.representation A.range.toRepresentation)

end Langlands.Endoscopy.TwistedGL
