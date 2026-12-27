# Separating orbital integrals by clopen tests

The bounded classes at the added places in J. Arthur, *A stable trace
formula I. General expansions*, §2, p. 31, are taken modulo the central
torus. This measure argument is a criterion for independence of the
corresponding orbital functionals. It applies to a general map
$\pi:P\to X$ into a second countable zero-dimensional space with its
Borel measurable structure.

`OrbitalEvaluation` realizes a linear functional on a subspace of
functions on $P$ by a scaled integral over a parameter space. The map
from that space to $X$ must be measurable and take values in a specified
set. Each test must be integrable on the parameter space. The
normalization is allowed to depend on the functional.

`independent` assumes nonzero functionals, pairwise disjoint Borel
sets for their images and closure of the test space under cutting by
preimages of clopen sets. Given a finite relation and a fixed test $f$,
`weighted` forms a complex measure for each term by using $f$ as a
density and pushing forward to $X$. The same combination of these
measures vanishes on all clopens by applying the relation to the cut
tests. Clopens form an intersection-stable basis containing the whole
space. Second countability ensures that this basis generates the Borel
sets, so uniqueness of vector measures gives vanishing on every Borel
set.

On the set for one index, its own measure gives the full value on $f$
and every other measure gives zero. Choosing $f$ with nonzero value
there forces the corresponding coefficient to vanish. The proof needs
neither open orbits nor finiteness of the unweighted measures. It
concerns finite linear relations.
