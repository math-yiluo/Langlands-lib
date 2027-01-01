# Testing transfer near singular source points

For a subset $S$ of a space $T$ and a predicate $P$ on locally constant,
compactly supported complex tests, `LocalIndicators S P` asks for the
following local property. For each $p\in S$ there is a neighborhood $U$
of $p$ such that for **every** compact clopen neighborhood $V$ of $p$
contained in $U$ one can find a test satisfying $P$ that agrees with
$1_V$ on all of $S$. Values outside $S$ can be chosen freely subject to
$P$. In particular no uniform choice of $U$ is required.

## Linear extension

Suppose $T$ is zero-dimensional, $S$ is closed and $P$ means membership
in a complex submodule $B$ containing all tests that vanish on $S$.
`LocalIndicators.all` proves that every test $f$ belongs to $B$. It
suffices to represent its restriction to $S$ by an element of $B$.

Work over the compact intersection of $S$ with the nonzero set of $f$.
At each point $p$ there, shrink the given neighborhood to a clopen set on
which $f$ is constant. This clopen set is compact since it lies in the
compact support. On each clopen subset containing $p$ we obtain a
representative of the cutoff of $f$ by multiplying an indicator
representative by $f(p)$. On a clopen subset missing $p$, subtract the
representative for its relative complement from that for the whole set.
This property passes to a union of two such neighborhoods by splitting a
clopen subset into its intersection with the first neighborhood and the
remainder in the second. Compact induction now gives one clopen set
covering the required intersection and a representative on it. Its cutoff
agrees with $f$ everywhere on $S$.

## Application to one matching system

`LocalMatching.solvableTests` is the submodule of source tests whose
orbital class has a solution of all matching equations in the stable
quotient. Over a characteristic-zero nonarchimedean local field, assume
`SliceVariation` for this system. Then `existsMatches_iff_indicators`
proves that existence of matches for all tests is equivalent to
`LocalIndicators` on `singularSources` with membership in `solvableTests`.
The forward direction uses the ambient compact clopen indicator itself.
For the reverse, the singular source projection is closed. Tests
vanishing on it have bounded classes and hence compactly controlled rows,
so the compact transfer theorem gives solutions. Apply the linear
extension result and choose a representative of each stable class.

This is a derived reduction of the individual transfer input to
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
I.4.11(i), pp. 95–96. It leaves the local indicator matches as hypotheses.
