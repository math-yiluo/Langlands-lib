# Local self-pair Euler identity for discrete-series σ-lifts

`sigmaLiftSelfPairLFactor` proves `SigmaLiftSelfPairLFactorStatement` at all
four independent universes. For a finite cyclic extension of residue degree
`f`, the certified denominator of the given σ-lift paired with its smooth
contragredient, composed with `X^f`, equals the product of the certified
denominators below. Each factor pairs the given square-integrable action
with its smooth contragredient twisted by a character trivial on norms.

The proof applies `sigmaLiftSelfPairLFactor_of_globalization` to four results.
`generalLinearDiscreteSeriesGlobalizationOfTwisted` supplies a cuspidal
presentation with the prescribed lower action and two auxiliary
supercuspidal components. `cuspidalCyclicBaseChangeLiftAnyDegree` supplies
the upper cuspidal presentation with the distributional lift at the selected
place. `sigmaLiftUniqueness` identifies the transported upper component with
the given local lift, with the norm of the globalization twist accounted for.
`cuspidalPairFunctionalEquationFactorization`, applied to
`RankinSelbergGlobal.archimedeanFactorization`, supplies the completed
cuspidal pair equations.

The reduction treats rank one and extension degree one by the local
comparisons. In the other cases it realizes the two fields as completions
of a cyclic number field extension and uses the actual cuspidal
contragredients. The lower determinant twists cancel against those on
their duals, leaving the norm characters on the second member of each
pair. The comparison matches the finite Euler factors away from the
distinguished place and compares the forward and reflected factors there.
The tempered pole bounds separate the two root regions. Equality of
forward root multiplicities and normalization at zero give equality of
the forward denominators in the common variable. The completion maps
identify the residue degrees, and the bijection of norm characters
reindexes the product by the family in the local statement.

The global comparison follows Henniart and Lemaire, *Changement de base et
induction automorphe pour GL_n en caractéristique non nulle* (2011),
II.6.18–II.6.19, printed pp. 132–134, with the self-pair specialization in
II.4.12, printed p. 96. The characteristic-zero identity also appears in
Arthur and Clozel, *Simple Algebras, Base Change, and the Advanced Theory
of the Trace Formula* (1989), Chapter 1, Proposition 6.9(i), printed
pp. 60–61.
