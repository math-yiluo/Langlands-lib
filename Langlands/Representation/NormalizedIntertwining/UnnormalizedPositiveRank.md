# Rational presentations in positive rank

`exists_unnormalizedPresentation_positive` starts with the given
additive Haar measure, the compatible quotient measure, and the admissible
finite-length representation of the embedded Levi at parameter zero.
Its coefficient growth exponent determines the decay region used for the
continuation. Pullback by the block determinants supplies a denominator,
which is nonzero at a block parameter in the region. The induced numerator
at each parameter is the transported `schemeNumerator`.

The fixed source compact picture embeds linearly in the chart of all
functions on \(K\). A linear retraction exists over \(\mathbb C\), and the
target chart map applies Weyl translation on \(K\) and tensor reindexing.
Precomposition with the fixed retraction and postcomposition with the
target map give a chart numerator. Polynomiality on all block parameter
characters follows by pullback of the global scheme polynomial family.
The restriction identities for the two maps and for the scheme numerator
give the chart equation of `RationalFamily`.

On the inversion cone, the denominator is nonzero by the decay region
inequalities. Dividing the transported numerator by it leaves the
transported integral. The integral transport lemma gives precisely
`IsIntertwiningIntegral` for the chart's value.
