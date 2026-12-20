# The regular open in an affine Springer fibre

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.3, p. 42,
defines the open immediately before Lemma 3.3.1 by requiring the map
from the whole disc to factor through the regular locus of the quotient
stack. On a torsor this means that the equivariant section lands in the
regular locus everywhere, the condition used in `regularInclusion`.

`IsOpenImmersionOnAffines` expresses representability of each affine
pullback by an open subscheme. Besides pointwise injectivity it requires
that for each test point over $A$ there be a subset $s$ of $A$ such
that over every $A$-algebra $B$ the point lifts precisely when the
image of $s$ generates the unit ideal. This is the functor of points
of $\bigcup_{a\in s}D(a)\subseteq\operatorname{Spec}A$.

`SpringerOpenStatement` states this property for the regular inclusion
when the target is separated and the specified open is invariant under
the action. Its second part specializes to a smooth section orbit
pulled back to the disc over $K$, with a parameter on that disc, and
restricts scalars along a finite field extension $K/k$. The geometric
claim about the Picard action in Lemma 3.3.1 is separate.
