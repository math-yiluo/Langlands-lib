# Jacquet nonvanishing from a split type of level `(x, 0)`: proof

Module `Langlands.BushnellKutzko.ZeroSecondLevelSplitTypeJacquetProof`.

- `zeroSecondLevelSplitTypeJacquet` proves `ZeroSecondLevelSplitTypeJacquetStatement`, with
  independent universes for the field, the representation `π` and the type: an irreducible
  admissible smooth complex representation of `GL_n(F)`, `n > 0`, containing a split type of
  level `(x, 0)`, `x ≥ 0`, has nonzero coinvariants under a conjugate of the unipotent
  radical of a proper standard block parabolic subgroup.

Proof. `zeroSecondLevelSplitTypeJacquet_of` of the module `SplitTypeJacquet.Reduction`
derives the statement from four results on `β`-extensions. They are supplied by
`maximalOrderBetaExtension`; by `betaExtensionDeterminantComparison_of`, of the module
`SplitTypeJacquet.BetaExtensionDeterminantCharacter`, applied to `betaExtension`; by
`nestedBetaExtensionInduction`; and by `nestedBetaExtensionTransfer`.

The reduction treats the two kinds of type separately. For level `(0, 0)`,
`levelZeroSplitType_jacquet` of the module `SplitTypeJacquet.LevelZeroCase` reorders the
cuspidal factors inside the finite group `U(𝔄_M)/U¹(𝔄_M)` of a maximal order and compresses
to a corner. For level `(x, 0)`, `x > 0`, `positiveZeroSplitType_jacquet` of the module
`SplitTypeJacquet.PositiveCase` moves the type to a maximal order `𝔅_M` of the centralizer
by the comparison of `β`-extensions on nested orders, reorders the cuspidal factors in
`U(𝔅_M)/U¹(𝔅_M)` so that a cut separates their classes, returns to the reordered order,
and there applies the Hecke-mean injectivity argument of
`jacquet_of_separatedFactors` at the element scaling one summand by a uniformizer of
`E = F[β]`. The pages of those modules describe the steps.

## Source

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993), Theorem (8.3.3), printed p. 291 (PDF p. 303), proof printed pp. 291–297 (PDF
pp. 303–309); split types of level `(0, 0)` and `(x, 0)` are Definitions (8.1.2) and
(8.1.4), printed p. 267 (PDF p. 279). The theorem of the book also says that the Jacquet
module along the parabolic attached to the type contains `ϑ_U`; the statement proved here
is the nonvanishing along some proper parabolic. The proof follows the book in its use of
the maximal order, of the comparison (8.3.5) and of the element `ζ` of (8.3.9)–(8.3.10),
printed pp. 294–295 (PDF pp. 306–307); it differs in reordering the factors in one step in
the finite quotient of the maximal order instead of by (8.3.4), and in applying the
argument of (8.3.9)–(8.3.10) to the reordered type at a cut separating the classes, without
a cover on an order of period two and without induction on the number of classes.
