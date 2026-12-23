# Detecting a rational class by changing the Weil cycle

The relative factor of Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.2.1–2, pp. 28–33, contains an
inverse pairing. For the regular inversion of I.4.9, pp. 91–92, this
module derives a sufficient test for the character rows from two kinds
of changes of the cycle in that pairing.

## Computing the test on the torus

Let $p$ be strongly regular, $A$ its full twisted centralizer and
$j:A\hookrightarrow T$ its inclusion in an enclosing torus. For a rational
point $q$ in the geometric $T$-orbit, `Transporter` specifies a locally
constant cocycle $c$ in $A(\bar F)$ such that for some conjugator $t$ in
$T(\bar F)$ from $p$ to $q$ we have
$$j(c_\sigma)=t\sigma(t)^{-1}.$$
This uses right conjugation. `exists_transporter` obtains the cocycle
from the represented centralizer and compares the equation in the
ambient group with the equation in $T$ by injectivity. Conversely
`Transporter.represents` uses the coboundary in the ambient group to
exhibit the class in the neutral fibre associated to $q$.

For a [dual change](CycleVariation.md) $D$ on $A$, evaluate
$P_D((j_D)_*c,z_D)$. Restriction of the pairing makes this the value of
$D$'s character at $[c]$. Two transporters for $q$ have the same class,
so `Transporter.pair_eq` proves independence of this test from their
choice.

## Sufficient changes of rows

Suppose a positive power $n$ of the twist is geometrically inner. The
Lean implication also permits $n=0$, in which case all primes divide $n$.
At each essential point take an enclosing torus and a nonempty collection
of rows through that point. Both conditions below require the root and
cycle comparisons of `RowAt.ChangesBy` throughout the matching locus.

* `WeilChanges` requires a change for each fixed dual point of $T$ and
  each row. Its [Weil projection](WeilDual.md) is adjoint to the map of
  Galois complexes and takes the changing cycle to the specified point.
  This gives `TateChanges` and hence all shifts from $T$.
* `PrimeChanges` requires that at each [prime test point](PrimeSeparation.md)
  there is a dual change on $A$ with nontrivial transporter pairing,
  usable from every row in the collection. The shifted row can depend on
  the starting row. The shift is the **positive** pairing value by the
  inverse convention in the relative factor. Thus the relative factor
  changes at the point, giving `PrimeSeparation`.

`characters_of_cycles` applies the prime separation criterion to these
changes. For a geometrically inner twist `characters_of_inner_cycles`
needs only `WeilChanges`, since $H^1(F,A)\to H^1(F,T)$ is then injective.
The existence of the indicated changes of complexes and the root term
comparisons are hypotheses in these deductions.
