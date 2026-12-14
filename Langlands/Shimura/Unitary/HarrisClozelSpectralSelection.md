# Local action on the support of a twisted trace

For a spectrum test $X$, a summand $i$ and a finite place $p$,
`SpectrumTest.NonzeroLocalAction` says that the integrated action of
$X_p$ on the local representation of $i$ is nonzero. If $p$ belongs
to the exceptional set and `X.coeff i` is nonzero,
`SpectrumTest.nonzeroLocalAction` proves this property.

For the division group, assume an exceptional factor of $X$ is the
first function of a pair of `DivisionSelectionTests`. Then
`SpectrumTest.supercuspidalSupport_of_selection` gives
`X.SupercuspidalSupport` at that place for the canonical realization
specified by the central split torus character hypothesis.

## Origin and proof

The first assertion is a vanishing criterion from the factorization of
restricted tests. If the integrated action vanishes, then
`placeHeckeOperator_smul_of_integrated` carries the relation between the
local action and zero times itself to the whole summand. Apply
`operatorTrace_summandCompression_restrictedTest` with the exceptional
set unchanged, comparing the test with itself at the singleton $\{p\}$.
The product of scalars is zero, forcing the twisted compression trace to
vanish.

Apply the selection property at the Haar measure of the spectrum to each
nonzero coefficient. The resulting local Jacquet–Langlands relation and
supercuspidality, together with `TraceSpectrum.localEmbedding`, exhibit
the required constituent of the canonical quotient representation.
