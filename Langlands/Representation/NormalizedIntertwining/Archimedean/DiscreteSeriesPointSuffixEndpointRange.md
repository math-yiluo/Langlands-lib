# The endpoint condition for the final suffix exchange

`DiscreteSeriesSuffixEndpointRangeStatement` concerns fine data built from
irreducible admissible discrete series blocks over ℝ and ℂ. The fine source
is weakly decreasing in the real parts of its exponents. Fix an entry of one
segment, and take as the old suffix all subsequent entries of that segment.
The new head is the fixed entry, with real exponent \(b\). Assume
`DiscreteSeriesEndpointPairIrreducibilityFor` over the field in use.

The theorem gives both `BandSegmentLocalRangeAt` and the final suffix range
comparison. The two normalized operators of that comparison are regular, and
the local range condition gives equality of their ranges as functions on the
ambient group. The comparison uses the fine source obtained by inserting the
head after the old suffix in reversed order and then undoing the reversal of
the enlarged suffix.

The entries in a segment have strictly decreasing real exponents, so their
positions in the decreasing fine source increase strictly with the segment
index. The insertion puts the old suffix in decreasing order of these
positions and places the head last. Reversing the interval therefore gives
an increasing bijection from the enlarged suffix to its occupied positions,
which is the identity after subtracting their starting indices. The
corresponding blocks are copies of one representation with complex exponents
decreasing by one. The entries in the band to their left come from between
the cuts at \(b+1\) and \(b\), so their real exponents belong to \([b,b+1)\).
The band endpoint criterion applies to this arrangement.

The final exchange and its endpoint bounds are from Mœglin and Waldspurger,
*Le spectre résiduel de GL(n)*, Annales scientifiques de l'École Normale
Supérieure 22 (1989), Lemma I.8(ii), printed pp. 637–638. The irreducibility
hypothesis is the sufficient endpoint case of the unlinked criterion in
§I.7, p. 624.
