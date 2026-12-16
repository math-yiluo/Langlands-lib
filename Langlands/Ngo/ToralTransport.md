# Automorphisms of the split toral quotient

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), §1.3, pp. 10–11, uses the action of the pinned automorphisms
on the split Weyl quotient to twist the characteristic space. Lemma 1.10.1
on p. 20 also uses stability of the discriminant divisor. The definitions
here give the split actions before twisting. They apply to all automorphisms
of a root datum $P$ and over any commutative ring $R$.

On functions, `toralTransport R P` acts on a linear generator by the
character-lattice automorphism itself. The symmetric algebra universal
property reduces the action laws to these linear generators. It restricts
to `toralAction` on the Weyl group. For an invariant function $f$,
an automorphism $d$ and a Weyl element $w$, the identity
$$w(df)=d((d^{-1}wd)f)=df$$
follows because the conjugate is again a Weyl element, by
`Langlands.LinearAlgebra.conjugate_mem_weylGroup_aut`. This gives
`invariantTransport R P`. Weyl elements act trivially on this algebra.
For a finite root set, `invariantTransport_discriminant` reindexes the
product over **all** roots by the automorphism of the index set.
The discriminant function itself is fixed, so its principal ideal is
preserved over every base ring.

`toralScalarMap_transport` checks compatibility with extension of
coefficients on generators. `invariantScalarMap_transport` follows by
restriction. `dilateToralPoint_transport` verifies commutation with
scalar multiplication on toral points over every test algebra, by the
same generator test.

`algSpecTransport` converts a left action on an algebra $A$ by algebra
endomorphisms into a left action on its relative spectrum. The morphism
for $d$ pulls functions back by $d^{-1}$, so the two reversals from
inversion and contravariance cancel. The group law supplies the inverse
morphisms. Applying this construction to the two algebras gives
`toralSpaceTransport` and `toralBaseTransport`. The equality
`toralSpaceTransport_cover` follows by applying the spectrum functor to
the commutative square for the inclusion of invariants. The preimage of
`toralRegular` is equal to itself by the basic open formula and the
invariance of the discriminant. Restricting these actions along a group
homomorphism into $P.\mathrm{Aut}$ gives the corresponding actions for
any specified group of based automorphisms.
