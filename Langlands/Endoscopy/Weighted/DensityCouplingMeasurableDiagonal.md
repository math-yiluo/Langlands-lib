# Keeping the unipotent density in Haar coordinates with a measurable diagonal

Arthur, *The local behaviour of weighted orbital integrals*, §5,
pp. 245–247, recalls Ranga Rao's expression for the unipotent orbital
measure. In the Lie algebra variable the measure includes the square
root of the absolute value of a polynomial and a restriction to an open
set. In §6, pp. 250–253 the weights are studied in polynomial
coordinates. For the shift in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.5, pp. 194–195, it is useful
to keep the original measure for orbit integration and to have additive
Haar measure for `OrbitChart.coordinates`.
`MeasurableDiagonal.DensityCouplingStatement`
is an elementary measure lemma for this purpose. It neither asserts
the orbital measure formula nor gives a proof of the lemma.

## Equal masses

[`EqualMassJointStatement`](DensityCoupling.md) asks for a measure with given sigma-finite
marginals of equal total mass. Infinite total mass is allowed. To see
the construction, partition each space into countably many pieces of
finite mass. Lay out consecutive half-open intervals of the corresponding
lengths starting at zero for each partition. The lengths of the pairwise
overlaps give a nonnegative matrix with the prescribed row and column
sums. Sum the products of the normalized piece measures with these
coefficients, omitting pieces of mass zero.

## A density on the region used by a test

`MeasurableDiagonal.DensitySectionStatement` starts with sigma-finite $\nu,\mu$ on $X$
and $\tau$ on a standard Borel space $Y$. The diagonal of $X\times X$
is assumed measurable, which is Mathlib's class `MeasurableEq X`.
Suppose $\nu$ and
$\mu\otimes\tau$ have equal total mass. On a measurable set $T$ of
finite $\mu$-measure, $\nu$ has measurable density $d$ with respect to
$\mu$. Assume that $d$ takes only countably many values on $T$ and
is bounded there by $\tau(K)<\infty$ for a measurable set $K$.
Require either that singletons have zero $\tau$-measure or that the
density is identically $\tau(K)$ on $T$.

There is a measurable $B\subset T\times K$ whose section over each
$x\in T$ has measure $d(x)$. The first projection sends the product
measure restricted to $B$ to $\nu$ restricted to $T$. Moreover there
is a joint measure on $X\times(X\times Y)$ with marginals $\nu$ and
$\mu\otimes\tau$ such that almost surely
$$
x\in T\iff (x',y)\in B,\qquad x\in T\implies x=x'.
$$

For each density value one may cut $K$ using the continuous cumulative
mass along a Borel embedding into the real line, taking the empty set
or all of $K$ at the endpoints. Countability allows the sections to be
assembled measurably. In the constant case take $B=T\times K$. Fubini
gives the projection identity. Map the restricted product measure by
$(x',y)\mapsto (x',(x',y))$ and add any coupling of the complements,
whose masses agree because the removed mass is finite.

The section assertion here differs from `Unramified.DensitySectionStatement`
in [DensityCoupling](DensityCoupling.md) by the hypothesis `MeasurableEq X`.
The measurable diagonal cannot be dropped. Without it, the almost sure
equality $x=x'$ has no meaning as an event, and it can fail for every
joint measure. Take $X=\{0,1\}$ with the trivial sigma-algebra,
$\mu=\nu=\delta_1$, $T=X$, $Y=\mathbb{R}$, $\tau=\delta_0$,
$K=\mathbb{R}$ and $d\equiv1$. Then every measurable subset of
$X\times(X\times\mathbb{R})$ is determined by its real coordinate. So
the set where $x\ne x'$ has outer measure $1$ under every joint measure.
The class `MeasurableEq` holds for standard Borel spaces, for
second-countable Hausdorff spaces in which open sets are measurable, and
for countable spaces with measurable singletons. It transfers along
measurable embeddings, since the diagonal of $X$ is the preimage of the
diagonal of the target. `EqualMassJointStatement` needs no such
assumption.

For a bounded region in the nonarchimedean application the absolute
values in the density have discrete nonzero range. The new variable
allows the polynomials to remain functions of $x'$ and the radical
variables alone. The indicator of $B$ can occur in the bounded
measurable coefficient of the test. This construction only requires
agreement of the two unipotent coordinates where the test can contribute.
