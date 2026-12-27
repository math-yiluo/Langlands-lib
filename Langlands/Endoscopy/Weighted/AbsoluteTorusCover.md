# Reflection on the simply connected torus

This derived calculation for the reflection method motivated by
Mœglin–Waldspurger I.6.3 (13) computes the action in degree zero of the
torus complex. It retains the information at the centre of the simply
connected group.

`AbsoluteTorus.Cover` requires a projection $\pi$ from degree zero to the
adjoint torus, the Cartan pairing on projected coroots, and generation of
degree zero by finite products of coroot evaluations. Thus homomorphisms
out of degree zero agree if they agree on each coroot. `Cover.diff`
applies this principle to obtain the differential at any point as a
quotient of the root values of its projection, with the denominator
indexed by the pullback permutation.

Suppose the action on the lattices satisfies `AbsoluteTorus.Acts` and
the cocharacter transformation subtracts the sum of the reflection
corrections for a finite set $S$. Then `Cover.reflect` gives
$$h(u)=u\bigg/\prod_{j\in S} j^\vee\big(j(\pi u)\big).$$
The proof applies the cocharacter action to a single generator and
expands its image using additivity in the coroot lattice. The Cartan
powers are precisely the evaluations of the projected generator.
Both sides are homomorphisms, so the generator calculation suffices.
`Cover.fixed` follows on the common root kernel. `roots_product` records
the Cartan product on an arbitrary tuple of coroots.

Finally `Acts.coroot_inv` and `Acts.root_inv` transfer a negative image in
either lattice to an inversion of the corresponding torus coordinate.
They apply in particular when the reflection exchanges the two members
of a pair up to sign.
