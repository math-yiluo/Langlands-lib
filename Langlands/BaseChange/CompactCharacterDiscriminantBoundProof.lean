import Langlands.BaseChange.CompactCharacterDiscriminantBoundStatement
import Langlands.BaseChange.CompactCharacterBound.CompactBoundReduction
import Langlands.HarmonicAnalysis.UnitConjugation.FourierBoundProof

/-!
# Harish-Chandra's compact discriminant bound for `GL_n`, proof

This module proves `Langlands.BaseChange.CompactCharacterDiscriminantBoundStatement`
(`compactCharacterDiscriminantBound`): for an irreducible admissible representation `ρ` of
`GL_n(F)` over a nonarchimedean local field `F` of characteristic zero and a compact set
`K ⊆ GL_n(F)`, the weighted character values `‖c‖ |D(g)|^{1/2}` are bounded for regular
semisimple `g ∈ K`. This is the local boundedness clause of Harish-Chandra's Theorem 16.3.

The proof applies `compactCharacterBoundReduction`, the semisimple descent of §21 from the
group to Lie algebras of centralizers, to `lieAlgebraFourierBound`, the Lie algebra bound of
Theorem 4.4 (3) (Corollary 6.2), taken with the algebra universe equal to the field universe.

Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups* (notes by
DeBacker and Sally, 1999), Theorem 16.3, printed p. 75; §21, printed pp. 84–86; Theorem 4.4,
printed p. 31; Corollary 6.2, printed p. 38.
-/

namespace Langlands.BaseChange

/-- **Harish-Chandra's Theorem 16.3, local boundedness**, for `GL_n` over a nonarchimedean
local field `F` of characteristic zero: for an irreducible admissible representation `ρ` of
`GL_n(F)` and a compact set `K ⊆ GL_n(F)`, there is a constant `C` with
`‖c‖ |D(g)|^{1/2} ≤ C` for every regular semisimple `g ∈ K` and every character value `c` of `ρ`
at `g`. -/
theorem compactCharacterDiscriminantBound.{u, uV} :
    CompactCharacterDiscriminantBoundStatement.{u, uV} :=
  compactCharacterBoundReduction.{u, uV} HarmonicAnalysis.lieAlgebraFourierBound.{u, u}

end Langlands.BaseChange
