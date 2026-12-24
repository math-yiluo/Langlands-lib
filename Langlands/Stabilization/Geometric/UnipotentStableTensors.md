# Stable orbital sums on tensor tests

Let $Y$ enlarge $V$ to $S$. This is a reduction of `StableTensor` to
ordinary orbital integrals, using Arthur, *A stable trace formula I.
General expansions*, §1, (1.4), (1.6), and the bounded product formula
of §2, pp. 31–32. The stable orbital integrals at both sets of places
are normalized as in `RegularNormalization`.

`RegularProducts` specifies an injective pairing of original orbital
classes with a set $K$ of ordinary classes modulo the torus at $S\setminus V$.
It requires the paired class to contain all points with the two given
restrictions. On a strongly regular stable class at $S$, the two restrictions
of any point whose first restriction lies in the original height domain
must occur in such a pair. For an **unbounded** $k\in K$ a further assumption
on ordinary orbital measures is used. For fixed extra test $g$ and stable
class at $S$, the orbital integral on $c\times k$ of $f\otimes g$ must be
the original orbital integral at $c$ of $f$ times a scalar independent of
$c$ and $f$ within that fibre. The construction of these product classes
and the unbounded measure formula are hypotheses of the reduction.

The proof of `RegularProducts.stablyNull` proceeds as follows.

1. `OrbitalRatio.vanishes` proves pointwise vanishing on an orbit suffices
   for vanishing of the normalized orbital integral. It evaluates the
   integrand on representatives of the centralizer quotient. For a regular
   orbit outside the product image, the height condition in `tensor_apply`
   forces this pointwise vanishing by coverage and uniqueness of the orbit
   through a point. This proves `off_range`.
2. For fixed $k$, take the finite preimage of the ordinary classes in a
   given regular stable class under $c\mapsto c\times k$. If nonempty,
   `original` makes this fibre into a regular stable class at $V$. Join
   points of its classes to a fixed representative of $k$, then restrict
   regularity and stable conjugacy. Conversely, an orbit stably related
   at $V$ can be joined to that same representative. At each extra place
   the needed relation follows from the relation of the initial joined
   point to itself. Completeness at $S$ now gives completeness at $V$.
3. For bounded $k$, `pair_bounded` identifies the paired class with
   `productClass` by exhibiting a common point. The ordinary factorization
   then follows from `pair_orbital` and `pair_apply`. With the unbounded
   hypothesis this proves `factor` for all $k$. Regrouping the finite sum
   by $k$ gives zero since every nonempty fibre contributes an original
   regular stable sum times the extra scalar.

For the second clause of `StableTensor`, `nonempty_extended` forms the
rational orbit of the identity and uses the diagonal inverse relation
of `TransferRowsStatement` to obtain an extended label. `stableTensor`
then applies `OrdinaryProducts.stable_ne_zero` under the ordinary basis
condition and independence of the extra bounded orbital integrals.
