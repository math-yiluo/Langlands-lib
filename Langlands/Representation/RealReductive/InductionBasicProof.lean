import Langlands.Representation.RealReductive.InductionBasicStatement
import Langlands.Representation.RealReductive.InductionFrobenius
import Langlands.Representation.RealReductive.InductionInStagesProof
import Langlands.Representation.RealReductive.InductionUnitarity
import Langlands.Representation.RealReductive.IrreducibleUnitaryMultiplicityProof

/-!
# Basic properties of normalized parabolic induction

For a linear real reductive group of inner type and a parabolic pair `P = MAN`, normalized
induction `Ind_P(σ ⊗ e^ν ⊗ 1)` is unitary for unitary `σ` and imaginary `ν`, induction in stages
holds for every parabolic pair of the zero Levi `M`, and for irreducible unitary `σ` one linear
bound `C dim τ` on the `K`-type multiplicities holds at every exponent `ν`, each induced
representation being admissible (Knapp 1986, §VII.2, printed pp. 169–171, and Proposition 8.4,
printed p. 207).

The third clause is reduced here to the admissibility and linear `K`-type multiplicity bound for
irreducible unitary representations of the zero Levi (`IrreducibleUnitaryMultiplicityStatement`),
which `irreducibleUnitaryMultiplicity` proves.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- **Basic properties of normalized parabolic induction**, given admissibility and a linear
`K`-type multiplicity bound for irreducible unitary representations of linear real reductive
groups. -/
theorem inductionBasicStatement_of_irreducibleUnitaryMultiplicity
    (hF : IrreducibleUnitaryMultiplicityStatement.{u, v, w}) :
    InductionBasicStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P hR
  exact ⟨fun σ ν hσ hν => inductionUnitaryStatement 𝔸 G R P hR σ ν hσ hν,
    fun Q => inductionInStagesStatement 𝔸 G R P Q,
    fun σ hu hirr => inductionTypeBound_of_irreducibleUnitaryMultiplicity hF P σ hu hirr⟩

/-- **Basic properties of normalized parabolic induction** for linear real reductive groups of
inner type (Knapp 1986, §VII.2 and Proposition 8.4): unitarity, induction in stages, and
admissibility with one linear `K`-type multiplicity bound for every exponent. -/
theorem inductionBasicStatement : InductionBasicStatement.{u, v, w} :=
  inductionBasicStatement_of_irreducibleUnitaryMultiplicity irreducibleUnitaryMultiplicity

end Langlands.RealReductive
