# The rank-one root calculation

`QuadraticLevi.signedRoots` proves `SignedRootsStatement` over a field $F$
of characteristic zero with quadratic field $E=F(\sqrt d)$. We use $E$
itself as the splitting field throughout.

The cocharacter lattice of the norm kernel in the embedding model of
`WeilGm` consists of the integral functions on the two embeddings with
sum zero. Evaluation at the identity gives `cocharacter`, an additive
equivalence with $\mathbb Z$. The other entry is its negative, and every
integer occurs by taking opposite entries. This is the calculation of
`LocalDuality.QuadraticKappa` with splitting of the minimal polynomials
provided by normality. Perfect duality gives `character`, evaluation on the
cocharacter corresponding to $1$. The pairing formula for restricted
characters is a dot product, so the restriction of the identity-embedding
character has value $1$. A nonidentity automorphism exchanges the two
embeddings. Equivariance of the pairing transfers its negative action to
characters, as in `LocalDuality.QuadraticCharacter`.

The extended inclusion is maximal and split. Use `rootDatumExistence`
for its reduced root datum. Since $\mathrm{SL}_2$ remains simply connected,
`splitSimplyConnectedCorootSpanIndependent` gives the full cocharacter
lattice as the integral span of coroots. The index type is nonempty since
the zero submodule cannot contain the generator. By
`Data.SL2EllipticTorus.coroot_generates_of_rankOne`, that generator is an
integral multiple of each coroot. The multiplier is a unit because the
coordinate of the generator is $1$. Pairing the corresponding root with
that generator gives $2$ or $-2$. Closure under negation and injectivity of
`character` give the reverse membership implication.

There are no internal roots for the identity inclusion into a commutative
group. Every inner automorphism there is trivial, so `weyl_orbit_id` gives
the singleton orbit. `leviWeyl_orbit` transports this calculation across
base change of the identity morphism. Finally, `CoverDatum.ofRoots` acts
on the underlying characters. The nonidentity automorphism exists by the
Galois cardinality formula, and it interchanges the two roots.
