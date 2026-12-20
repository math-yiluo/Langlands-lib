# Cyclic coefficient bounds for a product of commuting subgroups

Let $f:H\to G$ and $g:J\to G$ be homomorphisms for which every element
of $G$ has the form $f(a)g(b)$. For spaces of functions $V$ on $H$ and
$W$ on $J$, `jointCoefficientSpace` consists of the functions on $G$ whose
pullbacks belong to $V$ in the first variable and $W$ in the second. If
$V,W$ are finite dimensional, so is this space. By
`PolyExpLimit.exists_finset_separating`, evaluations at finitely many
$a$ determine a function in $V$. Hence the corresponding finitely many
$W$-valued rows determine the whole function on $G$.

Assume now that the images commute and the action preserves norms.
`HasFiniteCyclicCoefficients.of_product` deduces a cyclic coefficient bound
from bounds on both restrictions at the same vector. In a slice with $b$
fixed, move the translation by $g(b)$ to the second argument of the inner
product. The resulting operator still commutes with the $H$-action. This
puts the slice in the prescribed finite-dimensional coefficient space.
Exchanging the roles gives the other slice condition.

`HasFiniteCyclicCoefficients.exists_of_product` treats a restriction along
$j:G\to M$ with `IsCentralizerFactor j` in an irreducible unitary action
of $M$. Here it suffices to have a possibly different nonzero vector for
each of $H,J$. Indeed the factor property passes to $j\circ f$ by
composition. Projecting a suitable translate of the second vector onto
the closed commutant orbit of the first, as in `KPLeviSeparateCoefficients`,
gives a common nonzero vector to which the preceding result applies.
