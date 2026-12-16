# Scalar extension for GL lattices over arbitrary coefficient maps

For a ring homomorphism $f:A\to B$ and a lattice $L\subseteq A((t))^r$,
`Lattice.extend f L.val` is the $B[[t]]$-span of the columns obtained by
applying $f$ coefficientwise. `LatticeBaseChangeStatement` asks for this
to be a lattice, for preservation of each symmetric bound, and for the
identity and composition laws as equalities of submodules. It also asks
for a $B[[t]]$-linear equivalence from $B[[t]]\otimes_{A[[t]]} L$ to this
span carrying $1\otimes x$ to the image column. The tensor product uses
`PowerSeries.map f` for its algebra structure.

This is the extension of a framed vector bundle along the induced map on
discs. The generator formula identifies its image on the puncture and
fixes the comparison uniquely. Injectivity is motivated by projectivity
of the extended module and invertibility of the comparison after
localizing at $t$. There is no flatness hypothesis on $f$. All rings in
the functor laws belong to one arbitrary universe.

This is a derived algebraic statement for the lattice model of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.1, printed p. 39. The source describes framed torsors on
Noetherian affine tests and gives the lattice identification over a field.
The module formulation here uses `Langlands.GroupScheme.Loop.Lattice`
for arbitrary commutative coefficient rings.
