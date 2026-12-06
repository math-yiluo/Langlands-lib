# Square-integrability in the signature unitary product

Kottwitz, *On the \(\lambda\)-adic representations associated to some simple
Shimura varieties*, §1, p. 657, uses square-integrability modulo the centre
in the archimedean packet. `HarrisKottwitzMatrixPacket` gives the corresponding
test on the multiplier-one matrix group using Haar measure. This module
reduces that matrix test to the action of the distinguished factor on a
multiplicity space.

Let \(U\) be the signature matrix group on a finite index type with
distinguished index \(d\), let \(U_d\) be the distinguished factor, and let
\(J\) be the compact kernel of projection to \(U_d\).
`HarrisMatrixMultiplicitySquareIntegrabilityStatement` considers a jointly
continuous, topologically irreducible unitary representation \(\pi\) of
\(U\) on a complex Hilbert space, and a continuous irreducible unitary matrix
representation \(\tau\) of \(J\). Assume the multiplicity space of \(\tau\)
in \(\pi\) is nonzero. For any Haar measures on \(U\), \(U_d\), and \(J\),
the square-integrability test for compact-finite coefficients of \(\pi\)
holds if and only if the test holds for the multiplicity action of \(U_d\).
Unitarity in both tests follows from unitarity of \(\pi\).

`harrisMatrix_memLp_product_iff` uses Haar uniqueness on \(U\). All Haar
measures there give the same \(L^2\) test as the pushforward of product Haar
measure under \(U_d\times J\simeq U\).
For the forward implication of
`harrisMatrixMultiplicitySquareIntegrability`, `finiteCoord` sends each
compact-finite multiplicity vector to a compact-finite vector of \(\pi\).
The diagonal coordinate calculation of
`isotypicCoefficientSquareIntegrability` then gives the test on \(U_d\).

For the reverse implication, `isotypicHilbertEvaluation` identifies the
Hilbert space of \(\pi\) with the Hilbert sum of copies of the multiplicity
space indexed by the coordinates of \(\tau\). Each coordinate projection
intertwines the distinguished compact subgroup, so the projected orbit
span of a compact-finite vector is finite dimensional. The coefficient on
\(U_d\times J\) is a finite sum of multiplicity coefficients times entries
of \(\tau\). Each multiplicity coefficient is square-integrable on \(U_d\),
and each entry is bounded on \(J\) by continuity and compactness. Haar
measure on \(J\) is finite, so the sum is square-integrable for the product
measure.
