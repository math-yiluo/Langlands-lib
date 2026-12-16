# Locally trivial Gram factors and the relative Hasse kernel

For a rational similitude $g$, `GramRelatedAt` tests the Gram relation
after scalar extension. `LocallyGram` tests the relation to the identity
over every completion of the rationals. A `LocalGramLift` is a rational
unit $x$ whose left Gram matrix $x\sigma(x)$ commutes with $g$ and satisfies
`LocallyGram`. The unit $x$ itself need not centralize $g$.

For regular $g$ in the division case, `LocalGramLift.relative` associates to
$x$ the relative Hasse class of $x^{-1}gx$ with the multiplier of $g$.
`relative_surjective` proves that the map is onto, and `relative_eq_iff`
identifies its fibres with rational `GramRelated` on the Gram matrices.

The construction combines the Gram conjugacy criterion of
`SimilitudeGramConjugacy` and the transporter calculation of
`HarrisKottwitzRegularStableFibre` with the classification
`locallyConjugateClassesEquivRelativeHasseKernel` of
`HarrisKottwitzCentralizerHasseKernel`. The criterion at each completion,
with the identity as first transporter, gives local conjugacy. Conjugacy
at the infinite place gives geometric conjugacy by
`isGeometricallyConjugate_of_isConj_diagonalPoints`. The rational and
extended point comparisons from `HarrisKottwitzRegularAdelicHasseFibre`
identify these conditions with those on group scheme sections. Conversely,
for a representative of such a class, the transporter calculation provides
a rational unit, and local conjugacy gives its required Gram factors. The
rational criterion detects equality in the quotient by rational conjugacy.
