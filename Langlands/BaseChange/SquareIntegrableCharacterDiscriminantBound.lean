import Langlands.BaseChange.SquareIntegrableCharacterDiscriminantBoundStatement
import Langlands.BaseChange.SquareIntegrableCharacterBoundReduction
import Langlands.BaseChange.CompactCharacterDiscriminantBoundProof

/-!
# Discriminant bound for the character of a square-integrable representation, proof

This module proves `Langlands.BaseChange.SquareIntegrableCharacterDiscriminantBoundStatement`
(`squareIntegrableCharacterDiscriminantBound`): for an irreducible representation `ρ` of
`GL_n(F)` that is square-integrable modulo the center, over a nonarchimedean local field `F` of
characteristic zero, `‖c‖ |D(g)|^{1/2}` is bounded over all regular semisimple `g` and all
character values `c` of `ρ` at `g`. This is Clozel's Proposition 4 with `r = 0`.

The proof applies `squareIntegrableCharacterBoundReduction`, Clozel's reduction to compact
sets, to `compactCharacterDiscriminantBound`, Harish-Chandra's local boundedness of
`|D|^{1/2} Θ` (Theorem 16.3).

L. Clozel, *Invariant harmonic analysis on the Schwartz space of a reductive p-adic group*,
in *Harmonic Analysis on Reductive Groups*, Progress in Mathematics 101 (1991), §3,
Proposition 4 and its proof, printed pp. 107–108. Harish-Chandra, *Admissible invariant
distributions on reductive p-adic groups* (notes by DeBacker and Sally, 1999), Theorem 16.3,
printed p. 75.
-/

namespace Langlands.BaseChange

/-- **Clozel's Proposition 4 with `r = 0`**, for `GL_n` over a nonarchimedean local field `F`
of characteristic zero: for an irreducible representation `ρ` of `GL_n(F)` that is
square-integrable modulo the center, there is a constant `C` with `‖c‖ |D(g)|^{1/2} ≤ C` for
every regular semisimple `g` and every character value `c` of `ρ` at `g`. -/
theorem squareIntegrableCharacterDiscriminantBound.{u, uV} :
    SquareIntegrableCharacterDiscriminantBoundStatement.{u, uV} := by
  intro F _ _ _ _ _
  exact squareIntegrableCharacterBoundReduction F (compactCharacterDiscriminantBound.{u, uV} F)

end Langlands.BaseChange
