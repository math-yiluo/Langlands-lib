# Local factors from a nonzero symmetric test action

Arthur, *The Endoscopic Classification of Representations*, §3.5, p. 161,
uses local components at the displayed places in the restriction to the
unramified spectrum before (3.5.9). `HeckeFactorDetectionStatement`
gives a sufficient condition for obtaining those individual components
from integrated Hecke actions.

Let $G$ be affine and locally of finite type over a number field $F$.
Suppose a topologically irreducible unitary action on a complex Hilbert
space has the integrated test operators of `TestAction` for the symmetric
Hecke space. Take any test $p$ in this space with nonzero operator.
At a place $v$ where the space is closed under products of slices
(`Splits`), write the adelic group as the product of $G(F_v)$ and the
kernel of projection to $v$. Then some $x$ in the first factor and $y$
in the second give a symmetric test
$$f(a,b)=p(a,y)p(x,b)$$
with nonzero operator. Its operator is a product $AB$, where $A$ belongs
to the bicommutant of the local action and $B$ to its commutant.

For a localization with the coordinate data, assume unitarity and
nonvanishing of the test action for each label with outside fixed vectors
over a retained datum. Assume the local expansions exhaust the irreducible
unitary representations at the indicated coordinates as in `Exhausts`.
The second assertion deduces `SingleFactors` using
`HeckeFactorOccurrenceStatement`. This criterion requires no separate
choice of a nonzero test for each place.
