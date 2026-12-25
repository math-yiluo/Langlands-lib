# Central correction of local conjugators

`heightConjugacy` proves `HeightConjugacyStatement`. The comparison
concerns the use of full local conjugacy for a central semisimple part
in Arthur, *A stable trace formula I. General expansions*, §2, p. 26,
and the height-domain orbital labels in the projection (2.6), p. 29.

First, `ComponentLocalization.toPlacePoints_surjective` uses the three
isomorphisms in the description of a local point. They identify the
component with the base change, pass to coefficient points, and change
the coefficient field to the completion. In the last step the inverse
field isomorphism supplies a preimage. For an adele trivial outside $S$,
choose these preimages on $S$. The evaluation formulas for insertion
then give the original adele at every place. This proves the range
description in `GlobalKGroup.mem_insertComponent_range`.

For a tuple $g$ of local points on a global component, write its inserted
adele as $zn$ by `adelicPositiveDecompositionStatement`. Here $z$ comes
from a positive point of the split component and $n$ has trivial
character logarithm. By `atFinitePlace_intrinsic`, $z$ is trivial at
every finite place. Since $S$ contains all archimedean places, the range
description produces $c$ inserting to $z$. Injectivity of insertion
transfers centrality from $z$ to $c$. The tuple $c^{-1}g$ inserts to
$n$, so the height comparison for insertion gives it trivial height.

Finally every tuple of component indices lifts to a global index $i$.
By `GlobalCentralTorus.domain_indices_explicit` the central height
domain on the tuple of indices of $i$ is the domain cut out on the
component $i$ by the height image of the central torus, which contains
the trivial height. Hence $c^{-1}g$ lies in that domain. Conjugation by
the central $c$ is the identity, so $c^{-1}g$ induces exactly the same
inner automorphism as $g$.
