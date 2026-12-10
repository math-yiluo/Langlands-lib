# Vandermonde pairings for unitary roots

`unitaryLieRootPolynomial` multiplies the coordinate differences belonging
to a finite set of roots. At zero its differential self-pairing evaluates
the iterated Fréchet derivative of the root product in the corresponding
root directions. Each difference in the differential symbol gives the
directional derivative along the difference of the two coordinate vectors.

The full root product has one ordered block of size \(n\) per unitary
factor. The compact root product splits each such block into the positive
and negative indices, preserving the order in each. The block
Vandermonde pairing gives \(k!\prod_{j<k} j!\) per block of size \(k\).
The formula for `unitaryLieVandermonde` includes its phase
\(\mathrm{i}^{d}\), where \(d\) is the number of full positive roots.
