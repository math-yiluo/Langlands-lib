# Positive indivisible restrictions from the selected coordinates

`selectedEquiv` identifies the selected coordinates in the diagram
enlargements with the positive indivisible restrictions. This gives the
index change for the comparison of Mœglin–Waldspurger I.6.3(13). It uses
closure of restrictions under the chart action and `Follows`, which
specifies a predicate on restricted roots that flips under negation and
agrees with the symmetric gauges and retained asymmetric signs. Giving
constant signs to the discarded rows preserves these conditions.

First forget the copy and the division into the support and its
complement. The resulting places are exactly those passing the symmetric
gauge test. The map is injective because the support decides the summand
and positivity recovers the copy outside the support.

`signedRoot` negates the root precisely on the second copy. If two
selected signed roots agree with different copy flags, their underlying
places have opposite roots. Both orbits being retained forces symmetry,
where the copy flag is always false. With equal flags injectivity follows
from `placeRoot_injective`. This argument works without `Follows`.

For surjectivity, take the place of a positive indivisible root. If
retained it passes the gauge test and has the first copy. Otherwise its
negative lies in a retained asymmetric row, where the second copy is
positive. Conversely each selected root is indivisible and positive by
the gauge conditions and the rule for negation.
