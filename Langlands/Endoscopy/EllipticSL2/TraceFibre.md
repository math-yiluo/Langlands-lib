# Comparing quadratic generators on regular trace fibres

The elliptic SL₂ calculation in T. Kaletha, *Lectures on the Stable Trace
Formula with Emphasis on SL₂*, Example 3.37, pp. 74–75, uses a generator
of a quadratic field. This module derives the effect of replacing the
square of that generator, using the matrix model and the entry formula
from `Factors`.

Let $d,e$ be nonsquares in a field $F$. A square root of $de$ gives
a unit $r$ such that $d=er^2$. The algebra isomorphism `changeGenerator`
sends $a+b\sqrt d$ to $a+rb\sqrt e$. It preserves the norm, hence gives
`changeGeneratorTorus` on norm-one points and identifies the norm
subgroups. In particular the functions `normWeight d` and `normWeight e`
agree. Every regular point in one presentation has a regular point with
the same trace in the other.

Conversely, in characteristic zero, equal traces give equal real
coordinates $a$. The norm equations then give $db^2=ec^2$, where $c$ is
the second imaginary coordinate. If $b\ne0$, then $de=(ec/b)^2$.
Thus a common regular trace forces the same quadratic square class.

Assume `LocalClasses` for both tori. At regular points with equal trace,
`factor_eq_of_regular_sameTrace` gives identical factors on every matrix
when the absolute value and the scalar $L$ are the same. Both factors
vanish away from the trace fibre. On it, both use the quadratic weight of
the matrix's upper-right entry. `reindex_orbitRep_of_sameTrace` uses the
two bijections with rational conjugacy classes to permute the two orbit
representatives up to SL₂-conjugacy. This argument allows independent
choices of the two nonnorms.
