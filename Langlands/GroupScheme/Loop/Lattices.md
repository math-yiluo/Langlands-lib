# The GL lattice functor

`Langlands.GroupScheme.Loop.lattices k r` is a covariant functor on commutative
algebras over a commutative ring $k$. It takes $A$ to `Lattice r A`, the
finite projective $A[[t]]$-submodules of $A((t))^r$ spanning all columns over
$A((t))$. On a map $A\to B$, `Lattice.map` takes the $B[[t]]$-span of the
coefficient images. Closure and functoriality use `latticeBaseChange`, which
also identifies the span with extension of scalars on the disc.

This is the lattice model suggested by Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Publ. Math. IHÉS 111 (2010), §3.1, p. 39. The paper
describes the GL lattices on field points. The construction on arbitrary
commutative test algebras is derived from the disc module description. This
module defines the functor and does not identify it with framed torsors.
