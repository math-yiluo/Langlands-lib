# Haar measure on the displayed factors

`heckeOutsideHaar` proves `HeckeOutsideHaarStatement`. For a trivial
central subgroup every shift in `OutsideShift` is the identity and has
character value one. Thus the outside value is exactly the indicator of
integrality at the finite places off the displayed set, with integrality
measured by the specified open subgroups.

Take the symmetric Hecke function provided by `ProductAt.unit`. On the
kernel of the finite projection it equals this indicator. The outside
units therefore form a closed set, the intersection of that kernel with
the level set of value one. The compact bound for the Hecke function
modulo the trivial subgroup contains this set, proving compactness.
Composing the Hecke function with the continuous projection onto the
kernel in `finiteSetDecomposition` recovers the indicator everywhere,
since the other coordinates have no effect on it. Its nonzero locus is
open.

For the measure calculation, write $p$ for the projection followed by
the given isomorphism and $i$ for insertion after the inverse isomorphism.
Write $U$ for the nonzero locus. Left translation by $i(h)$ preserves
$U$, and $p i$ is the identity. Thus projecting the restriction of the
source Haar measure to $U$ gives a left invariant measure. Each nonempty
open set containing $h$ has an open preimage meeting $U$ at $i(h)$, so
its measure is positive. For a compact set $K$, the part of its preimage
in $U$ lies in the compact image of $K \times (\ker p \cap U)$ under
$(h,z) \mapsto i(h)z$. Indeed, use $h=p(x)$ and $z=i(h)^{-1}x$.
The second factor consists precisely of the outside units just shown
compact. This proves finiteness on compact sets. Haar uniqueness on the
locally compact second countable target now gives the positive real
multiple of the prescribed target measure.
