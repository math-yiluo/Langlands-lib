# The one-step identity on a single segment variable

Fix a segment $\Delta$ of length at least two. Suppose its last member
is realized by the irreducible supercuspidal test $\tau$ and its base
by the conjugate dual test. Write $P_n$ for `specialAt` and $D_j$ for
`ordinaryDerivative`, with the involution and continuity assumptions of
`ordinary_specialAt_X`. For every segment $\Gamma$ and rank $j$ this
theorem proves

$$
 D_j P_{d+j+d}(X_\Gamma) =
 P_j\big(\partial_{\mathrm{base}(\Delta)}
         \partial_{\mathrm{last}(\Delta)} X_\Gamma\big).
$$

`polynomialStep` is the integral linear composite of the two indicated
derivations. `polynomialStep_mul` applies the Leibniz rule twice, giving
two terms with both deletions in one factor and the two cross terms.
`ordinary_specialAt_one` verifies the comparison on the unit by rank.

The proof computes $P_n(X_\Gamma)$ by taking a component of the
homogeneous special class. In the correct rank this is the class of any
`SegmentModel` by the upgrade of an irreducible quotient to a segment
head. The same calculation for the shortened variable gives the class
of a `SegmentInterior`. In length two the polynomial is the unit and
the representation is the rank-zero trivial line. In the wrong rank,
both sides vanish by the homogeneous inclusions and `degree_interior`.

Two segments with identical base and last members have equal length by
injectivity of the integral twists. Hence every other variable misses at
least one test. On polynomials this gives `polynomial_of_ne`, while on
representations uniqueness of the realized cuspidal data permits
`SegmentModel.ordinary_of_miss`. On a match the proof applies
`SegmentModel.ordinary_interior` and the interior class computation.

This is the single-variable part of the one-step identity in
`expansion_of_segment_products`, motivated by the ordinary support
calculation before Lemma C.3.1 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3. The identity on products also requires the terms in
which the two tests meet different factors.
