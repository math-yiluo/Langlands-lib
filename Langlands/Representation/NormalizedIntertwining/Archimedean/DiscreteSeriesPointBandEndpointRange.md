# The endpoint criterion in a band exchange

`DiscreteSeriesEndpointPairIrreducibilityFor` is the irreducibility condition
for an induction of two twists of centered segment quotients when their
endpoints fail `SegmentEndpointsSeparated`. For a segment of length \(k+1\)
twisted by \(x\), these endpoints are \(\operatorname{Re}(x)-k/2\) and
\(\operatorname{Re}(x)+k/2\). Failure of the endpoint inequalities implies the
unlinked condition in Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*,
Annales scientifiques de l'École Normale Supérieure 22 (1989), §I.7, p. 624.

`DiscreteSeriesBandEndpointRangeStatement` takes that irreducibility condition
as a hypothesis over each of ℝ and ℂ. The fine inducing blocks are irreducible
admissible discrete series. The right interval consists of copies of one block
at consecutive decreasing complex exponents. Every entry of the band on its
left has real exponent in \([b,b+1)\), where \(b\) is the upper real exponent
of the segment. Then `BandSegmentLocalRangeAt` holds for the exchange.

For each crossing, the tail permutation has already moved the segment past
the entries to the right of the active singleton. Its inverse sends the
segment back to the original interval and fixes the singleton. The two-factor
realization of the comparison reversal identifies the upper endpoint of the
first factor with \(b\) and both endpoints of the second factor with the
singleton's real exponent. These exponents differ by less than one, so the
upper endpoint inequality fails in each orientation. The irreducibility
hypothesis and the singleton comparison give the required local range
condition at every crossing. This is the endpoint calculation of Lemma
I.8(ii), printed p. 638.
