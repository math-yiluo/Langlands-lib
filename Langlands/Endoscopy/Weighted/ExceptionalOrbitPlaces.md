# Finite coordinates for restricted matching tuples

Consider a family of indexed local orbits. An `ExceptionalSet` is a finite
set $Z$ of places such that, outside $Z$, the cell set has at most one
element and the identity coset passes the local test. Such a set exists
when both conditions hold almost everywhere. It can be enlarged freely.

## The identity cell

At a place where the identity passes the test, its Frobenius defect is
one. Local coverage gives a cell $c$ and a centralizer element carrying
its representative to the identity coset. Translate the representatives
by this element. The translated twist at $c$ is one by injectivity of
the embedding. The signed index formula is unchanged by translation, so
the ordinary index of $c$ is zero. The existence of this translation also
ensures that the adjusted representative used in the restricted family
is integral.

## Restriction and matching

Outside $Z$ this cell is unique. Consequently any tuple of cells belongs
to the restricted family, since its representatives are integral off $Z$.
`ExceptionalSet.restrict` identifies the restricted tuples with the
product of the cell sets over $Z$. The inverse extends by the identity
cell. This description remains valid if a cell set at an exceptional place
is empty.

For homomorphisms $f_v$ from the local index groups to a common abelian
group, the support calculation gives
$$
 \sum_v f_v(\operatorname{ind}_v(c_v))
   =\sum_{v\in Z} f_v(\operatorname{ind}_v(c_v)).
$$
`ExceptionalSet.fibre` restricts the equivalence to the fibres over any
prescribed value of this sum. Its forward map still takes the original
coordinates at places in $Z$.
