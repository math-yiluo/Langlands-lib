# The torus isomorphisms in the localization diagram

Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §3.7, Theorem 3.7.3 and Corollary 3.7.4,
p. 47, compares the global torsion group of cocharacters with rigid
cohomology by a natural family of isomorphisms. `Global.TorusFamily E`
is the type of objectwise group isomorphisms for a fixed global extension
$E$. We use additive notation on rigid classes via `Additive`. The
property `TorusFamily.Natural` expresses commutation with maps of the tori
and finite subgroups, using the induced maps on the chosen quotient tori.

For a family $W$ of canonical local extensions, `localTorusFamily` takes
the local family at $v$ supplied by
`Rigid.exists_isKalethaTorusFamily`, with the invariant `placeInvariant v`.
It satisfies the local normalization including the restriction to the
band and the ordinary Tate–Nakayama condition by `localTorusFamily_spec`.
`localTorusFamily_eq` uses `Rigid.torusIsomorphismUniquenessStatement` to
prove independence of the choice among families with these properties.
These two Library results implement the local isomorphism cited in the
second diagram of Theorem 3.7.3.

The property `TorusFamily.Localizes` requires the square at each place
for all canonical local extensions in such a family and every compatible
localizing map. On a global pair $[Z\to S]$ its equation is
$$
\operatorname{loc}_v(\iota_{\dot V}(x))=\iota_v(l_v(x)).
$$
`localTorusEquiv` composes the comparison of the stabilizer quotient with
the completed lattice and the local isomorphism for the base changed pair.
Their direct sum `torusSumEquiv` is the vertical arrow on families of
finite support. `TorusFamily.Localizes.apply` expresses its value on a
family of orbit sums by localization, under the square property. Existence
of a global family and its normalization in the first diagram of the
theorem are separate mathematical assertions.
