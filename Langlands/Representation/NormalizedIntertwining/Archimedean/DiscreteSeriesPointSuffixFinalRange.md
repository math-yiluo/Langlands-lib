# The range comparison in the final suffix exchange

`DiscreteSeriesSuffixFinalRangeStatement` applies to irreducible admissible
discrete series blocks over ℝ and ℂ. The fine exponents start in decreasing
real order, and the entries selected for the old suffix have real parts
strictly below the new head. The two cuts \(c\) and \(d\) retain the exponents
at least one above the head and the exponents at least as large as the head,
respectively. In the insertion order with the head last in the enlarged
suffix, the final exchange moves the interval of length
\(\lvert\mathrm{chosen}\rvert+1\) across the preceding band \([c,d-1)\).

Use the order obtained by undoing the enlarged suffix reversal as the source.
The normalized composite for reversing the suffix and then exchanging the
intervals is regular. The normalized reversal at the new position, starting
after the exchange in the unreversed order, is also regular. Their ranges as
functions on the ambient group agree under `BandSegmentLocalRangeAt`, the
local range condition for every successive singleton crossing of the band.

The proof uses the insertion order to locate the old suffix entries and the
head. The enlarged suffix is increasing in real part in that order, so
undoing the reversal makes it decreasing. Each retained band exponent has
real part at least as large as that of the head. These bounds supply the
regular values via inversion holomorphy. The normalized cocycle expresses the
composite as the two successive values to which the band comparison applies.

The two cuts and the final exchange are from Mœglin and Waldspurger,
*Le spectre résiduel de GL(n)*, Annales scientifiques de l'École Normale
Supérieure 22 (1989), Lemma I.8(ii), printed pp. 637–638.
