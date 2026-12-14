# Determinant coinvariants of the translated Hodge position

`cocharacter_of_test_coset` derives `HasVirtualCocharacter` from the unshifted Hodge double coset. This is the determinant calculation underlying the cocharacter condition in `HarrisKottwitzRegularVirtualOccurrence`. The input is an equality
\[
 \delta\sigma(y)=y k t l
\]
with \(k,l\) in the extension level and \(t\) the Hodge representative.
The level factors have unit multiplier and determinant valuations. Arithmetic Frobenius preserves the multiplier valuation, so cancellation gives the multiplier valuation of \(p\).

For an Iwasawa cocharacter \(a\) of \(y\), `determinantExponent` sums its labelled exponents at each CM embedding. Upper triangularity identifies the determinant valuation of \(y\) with that of \(p^{d_i}\) for these sums \(d_i\). The conjugate label reverses the order of the diagonal and replaces each exponent by its complement relative to the multiplier exponent. Hence the two sums add to \(n a_1\). The determinant of the Hodge representative is \(p^{h_i}\), by counting the indicated diagonal entries. The entrywise Frobenius comparison identifies the twisted determinant valuation at \(i\) with the original one at \(\rho i\), where \(\rho\) is `frobeniusPerm`. Thus the exponent for \(\delta\) is \(h_i+d_i-d_{\rho i}\). Taking the negatives of the sums and of the multiplier exponent gives the required integral coboundary.

`VirtualCountPosition.cocharacter` applies this calculation to the first coset equality of `HarrisKottwitzRegularVirtualCount`. `VirtualCountPosition.lattice` extracts the finite generation, spanning and inclusion conditions from the translated lattice bounds.
