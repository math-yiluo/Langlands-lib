# From toral exponential bounds to a bound at a split element

For a function $\Theta$ on a group, `normalizedRegularValue` is its norm
multiplied by the square root of the absolute shifted adjoint characteristic
coefficient at the generalized fixed dimension. `HasToralExponentialBounds`
asks for an upper bound on this value at regular points $a\exp X$ for small
$X$ in each full-rank toral subalgebra fixed by $a$. The bound and the size
of the neighborhood may depend on the subalgebra.

For an invariant distribution on a group of Harish-Chandra class with a
smooth representative on the regular locus, these bounds imply the local
regular discriminant bound at any $a$ where the orbit and fixed spaces are
complementary. The argument works in a boundaryless manifold model.

First, conjugation preserves the shifted characteristic polynomial by
similarity. It preserves the regular representative on the regular set by
uniqueness and elsewhere by the zero extension. Hence the normalized value
is constant on conjugacy classes.

Let $x$ be regular in the fixed Lie algebra. For sufficiently small nonzero
$t$, the element $b=a\exp(tx)$ is regular by the slice comparison and
homogeneity of the Lie algebra discriminant. Its fixed Lie algebra is toral
of full rank and contains every fixed vector commuting with $x$. In
particular it contains $x$, so by commutativity all its vectors are fixed by
$\exp(tx)$ and therefore also by $a$.

Restrict the normalized value to the translated exponential of the fixed
Lie algebra. Its adjoint flows act by group conjugation, since the inclusion
intertwines the adjoint exponentials and the conjugating elements commute
with $a$. The preceding toral subalgebras give the individual centralizer
bounds. A linear retraction onto each subalgebra transports the neighborhood
condition, and zero extension treats singular points. The uniform estimate
of `RealAdjointCartanBounds` now applies. Finally the local exponential
conjugation chart and the regularity comparison carry this estimate to a
neighborhood of $a$ in the group.
