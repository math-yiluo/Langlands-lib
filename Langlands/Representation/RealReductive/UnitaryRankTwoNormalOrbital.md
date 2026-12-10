# Weighted orbital integrals on size-two normal lines

`unitarySignatureWeightedLineOrbital` integrates a matrix test over the
signature group with trace-normalized Haar measure. Its argument is the
conjugate of the imaginary diagonal with coordinates \(tv\), and its
weight is \(2it\). At size two with \(v=(1,-1)\), this is exactly the
linear Vandermonde on the normal line.

For signature \(1\), the singleton product measure transports to the
signature measure by evaluation. This identifies the weighted line
integral with the restriction of `unitaryWeightedLieOrbital`. The affine
line derivative formula follows from the Fréchet chain rule on open sets
and translation invariance of iterated derivatives. It transfers the
uniform angular derivative bounds and
`tendsto_unitaryRankOneOddDerivative` to scalar derivatives on the
punctured line.

For the definite signatures the group is compact. A conjugate of the
imaginary diagonal depends linearly on \(t\), and its linear map depends
continuously on the conjugator. The compact parameter integral theorem
makes the weighted line integral smooth through zero, giving bounded
derivatives and their limits there. These two cases prove
`unitarySignatureWeightedLineOrbital_rankTwo`.
