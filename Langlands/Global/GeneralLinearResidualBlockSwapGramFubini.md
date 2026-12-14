# Interchanging the compact average and the Gram contour

For a family of complex scalars $f(k,z)$, `HasGramLineInterchange ν f a` concerns the Gram coordinate $z=a+2\pi i x$ with a single real coordinate. For every continuous weight $W$ of at least quadratic decay on this line, the conjugate of $W(z)f(k,z)$ is absolutely integrable for the product of $ν$ with coordinate volume. Integrating first in $x$ and then in $k$ gives the Gram integral of the compact average with the same weight.

## Derivation

`exists_aeMeasurable_gramLine_of_finiteDimensional` takes a finite-dimensional family with the meromorphic pole profile for all scalar tests and a linear map to measurable functions modulo null sets. Apply the profile to each coordinate in a finite basis. The resulting meromorphic functions are measurable and agree with the coordinates on a common right half-plane. The basis expansion gives joint almost everywhere measurability on each vertical line there.

For finite $ν$, `hasGramLineInterchange_of_bound` combines joint almost everywhere measurability with a uniform bound. Apply `integrable_blockSwapGramLineValue` to the constant scalar one to integrate the weight alone. The bound gives absolute integrability on the product, so Fubini's theorem applies. Conjugation and multiplication by the weight commute with the inner compact integral.

`exists_hasGramLineInterchange_blockSwapLeviPairingOnLine` applies these facts to the block-swap Levi pairing of a cuspidal-pair section and a cuspidal automorphic target test, assuming the operator pole profile. Take a half-plane on which the operator span is finite dimensional and both the compact-times-Levi and individual Levi integrals converge absolutely. Span induction extends both integrability results to every vector in that span. Pairing with the test at each compact point now defines a linear map with measurable outputs up to null sets. The finite basis argument applies to this map. The bound comes from `exists_hasUniformBlockSwapRightLineBound`, giving interchange on every sufficiently far right line.
