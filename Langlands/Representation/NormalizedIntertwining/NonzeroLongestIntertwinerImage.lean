import Langlands.Representation.NormalizedIntertwining.Basic
import Langlands.Representation.Classification.ConstituentRelations
import Langlands.Representation.Classification.Tempered
import Langlands.Representation.Unitary.Basic

/-!
# Images of nonzero intertwiners to the reversed induction

For square-integrable unitarizable inducing blocks with weakly decreasing real
exponents, every nonzero map to the reversed induction has image the irreducible
head. This representation-theoretic form of the image conclusion applies to
normalized values once their nonvanishing is known.
-/

namespace Langlands.NormalizedIntertwining

open GeneralLinear

universe uF uV

namespace QuotientImage

/-- The block hypotheses in the Langlands quotient image theorem. -/
def IsUnitarySquareIntegrableBlocks {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
    (T : F.TopologicalData) {N : ℕ} {B : BlockShape N}
    (δ : Blocks.{uF, max uF uV} T B) : Prop :=
  ∀ i, letI := T.topology
    Representation.IsIrreducible (δ i).representation ∧ (δ i).IsAdmissible ∧
      IsUnitarizable (δ i).representation ∧ T.IsSquareIntegrable (δ i).representation

end QuotientImage

/-- Every nonzero intertwiner from the ordered induction to its reversal has
range the irreducible head of the ordered induction. -/
def NonzeroLongestIntertwinerImageStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p) (T : F.TopologicalData)
    (N : ℕ) (B : BlockShape N) (δ : Blocks.{uF, max uF uV} T B),
      QuotientImage.IsUnitarySquareIntegrableBlocks.{uF, uV} T δ →
      ∀ (s : Fin B.length → ℂ), Antitone (fun i => (s i).re) →
        ∀ (A : InducedMap T B δ s (permutedBlocks Fin.revPerm δ) (permutedParameter Fin.revPerm s)),
          A ≠ 0 → letI := T.topology
          Classification.IsIrreducibleHead (induced T B δ s).representation A.range.toRepresentation

end Langlands.NormalizedIntertwining
