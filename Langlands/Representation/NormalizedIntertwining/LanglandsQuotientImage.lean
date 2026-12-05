import Langlands.Representation.NormalizedIntertwining.Normalized
import Langlands.Representation.Classification.LanglandsData
import Langlands.Representation.Unitary.Basic

/-!
# The Langlands quotient as the image of the longest normalized intertwining operator

Mœglin–Waldspurger (1989), §I.2 (1), p. 609: for square-integrable irreducible
`δ_1, …, δ_r` and `Re(s_1) ≥ ⋯ ≥ Re(s_r)`, with `w` the longest element of `S_r`,
`N(w, δ, ·)` is holomorphic at `s`, and its image is the unique irreducible quotient of
`I(δ, s)`, the Langlands quotient. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

/-- MW §I.2 (1): for irreducible square-integrable unitarizable blocks `δ_i` and
`Re(s_1) ≥ ⋯ ≥ Re(s_r)`, `N(w, δ, ·)` is holomorphic at `s` for the order-reversing
permutation `w`, and the image of its value is the irreducible head of `I(δ, s)`: an
irreducible quotient whose kernel is that of every irreducible quotient. -/
def LanglandsQuotientImageStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (N : ℕ) (B : BlockShape N) (δ : Blocks.{uF, max uF uV} F.canonicalTopologicalData B),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ i).representation ∧ (δ i).IsAdmissible ∧
        IsUnitarizable (δ i).representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable (δ i).representation) →
    ∀ s : Fin B.length → ℂ, Antitone (fun i => (s i).re) →
      IsNormalizedHolomorphicAt F ψ ν Fin.revPerm δ s ∧
        ∀ A, IsNormalizedValue F ψ ν Fin.revPerm δ s A →
          letI := F.canonicalTopologicalData.topology
          Classification.IsIrreducibleHead
            (induced F.canonicalTopologicalData B δ s).representation
            A.range.toRepresentation

end Langlands.NormalizedIntertwining
