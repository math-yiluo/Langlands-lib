# Split clauses of the regular similitude fundamental lemma

`UnramifiedSimilitudeSplitRegularFundamentalLemma` restricts the regular
spherical and hyperspecial unit statements of
`SimilitudeRegularFundamentalLemma` to data with split base coefficients.
For each such datum it asks for `RegularStableMatching` for every
`IsNormPair` and for the pair of hyperspecial units.

The split hypothesis is `UnramifiedSimilitudeDatum.IsSplit`, the existence
of a coefficient equivalence with two scalar factors that exchanges them
under conjugation and embeds scalars diagonally. The dichotomy
`isSplit_iff_not_isField` makes a proof of these clauses applicable to every
datum whose base coefficient algebra fails `IsField`. Proving the two
published statements also requires their clauses for the field branch.
