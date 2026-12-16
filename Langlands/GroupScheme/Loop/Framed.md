# Framed disc torsors and extension of coefficients

For a group scheme $G$ over $k[[t]]$ and a commutative $k$-algebra $A$,
`discSpec A` and `puncturedSpec A` are the spectra of $A[[t]]$ and $A((t))$
over the original disc. The map `puncture A` is induced by inverting $t$.
`discGroup G A` is the base change of $G$ to the new disc.

An object of `Framed G A` is a left fppf torsor for this group together
with a section over the puncture. The section specifies a trivialization
by sending an element of the group to its translate of the section.
`Framed.Rel` requires an equivariant isomorphism carrying the first section
to the second. The set `Grassmannian G A` is the quotient by this equivalence
relation.

For $A\to B$, `Framed.map` pulls the torsor back along the morphism of
discs. It transports the action using the canonical comparison of iterated
base change with direct base change. The section on the new puncture is the
unique lift given by the original section and the inclusion of the new
puncture. `Framed.Rel.map` checks preservation of the section after pulling
back an isomorphism, so `mapGrassmannian` is defined on the quotient.

This implements the framed description in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §3.1, p. 39, with a single disc and arbitrary affine
test algebras. For a place with residue field $k_v$ finite over the ground
field one uses $k_v$ as the coefficient base and tests on $k_v\otimes_k A$.
The definition allows a general group scheme and takes classes even before
one has proved triviality of framed automorphisms. No inference about
representability or triviality of the torsor over the whole disc is built
into it.
