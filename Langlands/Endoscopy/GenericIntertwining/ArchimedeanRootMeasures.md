# Compatible quotient measures for ratios of Weyl lifts

Fix root bases $B$ for a common split component $S$ and a positive
scale $r$ for each real coordinate. For two lifts $a,b$ from $S$, write
$w$ for their ratio and $d$ for the real dimension of its inversion
space. `B.additive r a b` is $r^d$ times the Lebesgue measure giving mass
one to the parallelepiped of `B.inversionBasis b w`. Equivalently, the
unscaled measure is the image of ordinary real coordinate volume under
the inverse basis coordinate map (`addHaar_eq_map`). `B.quotient r a b`
is the image by `w.expDomain`.

The construction derives from `ArchimedeanRootBases` and
`ArchimedeanExponentialProduct`. An inclusion between the ranges of two
finite bases gives a bijection of indices, since the two cardinalities
are equal. Reindexing leaves the normalized Lebesgue measure unchanged.
Applying this to the image of the product basis under `inversionSum`
proves the linear measure identity, since the dimensions add and the
Lebesgue measure of a product basis is the product of the measures.
`productChart` then gives the exact quotient measure identity whenever
there is no cancellation.

The quotient measure is nonzero, sigma finite and finite on compact sets,
and satisfies `MeasureLaw` by `ArchimedeanReverseChart`. If the inversion
set is empty, `class_eq_one` and the exponential coordinates make the
inversion space a singleton. Its dimension is zero and its full space is
the basis parallelepiped, so the quotient has mass one.

The bases and scale are parameters. Relating particular choices to a
splitting and a self-dual field measure requires a separate coordinate
comparison.
