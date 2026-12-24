# A pointwise criterion for transport of unipotent rows

The rational orbit sum in Arthur, *A stable trace formula II. Global descent
formulas*, §1, (1.4), involves rational conjugations whose images preserve
the semisimple element of the quotient. The raw coefficients of *A stable
trace formula I. General expansions*, (2.4) and (2.6), are attached to
representatives with specified measures. This module isolates what must be
checked on each pair of representatives in order to reindex these coefficients.

`GlobalKGroup.rationalAt_injective` selects a place in a nonempty $S$,
undoes the localization isomorphism and uses injectivity of scalar extension
on the affine group. For a rational $g$ whose diagonal tuple is a local lift,
`GlobalCentralExtension.conjugate_of_localLift` first uses commutation in
the local quotient, then diagonal injectivity in the quotient group. Thus
$g^{-1}sgs^{-1}$ lies in the rational kernel, giving $g^{-1}sg=zs$ for a
rational central $z$.

`InvariantTerm.PreservesRows` asks for equality of the raw scalars and a
measure-preserving change of orbital quotients whenever two normalized pure
rows are related by such a rational conjugation followed by a correction in
the local descendant. `pairAt_unipotentAt` identifies their included points
with the unipotent coordinates of the Jordan products.

* `rowTransport_of_preservesRows` takes an archimedean place in $S$, obtains
  the central relation and uses `pairPermutation` with the rational component
  ratio statement. Its graph is the required relation on points by
  `LocalDescendant.conjugateBy_iff`. This supplies a single permutation
  transporting all the rows.
* `preservesRows_of_rowTransport` uses the additional local transportability
  of each lift. The permutation supplied by `RowTransport` has the expected
  target label by `OrbitalTransport.orbitalRatio`. For any other proposed
  target related by the pointwise conjugation, `translatedLabel_iff` gives
  the same label. Detection of conjugacy and distinctness of the indices
  identify the targets, transferring the raw and measure equalities.

Neither implication constructs a measure-preserving map from conjugacy alone.
