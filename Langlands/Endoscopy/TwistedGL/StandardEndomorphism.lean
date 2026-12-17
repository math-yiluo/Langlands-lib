import Langlands.Representation.Classification.LanglandsData
import Langlands.Representation.NormalizedIntertwining.Basic

/-! # Scalar endomorphisms of the GL standard module -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear NormalizedIntertwining

universe uF uV

/-- The scalar endomorphism assertion used before Theorem 3.4.2.
The real parts may tie, as in the second order of the strings. -/
def StandardEndomorphismStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData)
    {N : ℕ}, 0 < N → ∀ (D : BlockShape N) (π : Blocks.{uF, max uF uV} T D)
      (s : Fin D.length → ℂ),
    (∀ i, letI := T.topology
      Representation.IsIrreducible (π i).representation ∧ T.IsTempered (π i).representation) →
    Antitone (fun i => (s i).re) →
    letI := T.topology
    let I := (induced T D π s).representation
    ∀ f : I.IntertwiningMap I, ∃! a : ℂ, ∀ x, f x = a • x

end Langlands.Endoscopy.TwistedGL
