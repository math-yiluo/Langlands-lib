# Comparing full diagram cycles with cycles on a common root system

These maps specialize `IteratedComparison` to the diagram calculation
for Mœglin–Waldspurger I.6.3(13). The input transports on the selected
coordinates can be obtained from `geomTransport` and `dualTransport`
in `DiagramCoordinateMap`. Each common complex uses a single family
indexed by the positive indivisible restrictions.

`toCommon` first restricts the geometric action along the Weil
homomorphism. It combines the support and its complement, projects and
transports the retained coordinates. In `toCommon_boundary` the source
is `fullPoint`. Its original cochain is the given geometric cochain
times the full inversion product. The proof uses `fullPoint_cycle`
with its sign, value, cycle and local constancy hypotheses.

`fromCommon` goes from common parameters to the iterated dual complex.
In `fromCommon_boundary` the target is `fullParameter`. Its original
cochain is the given parameter divided by the supported root product
and multiplied by the correction from the complement. The proof uses
`fullParameter_cycle` with a Weil lift, continuity, regularity, the
parameter cycle condition and odd multiplicities on the support.

In both comparisons the common cycle is assumed to have unit auxiliary
point. The two auxiliary points in the diagram are already one. The
boundary criteria therefore need only two comparison equations per side,
one for the indicated original cochain and one for the original point.
