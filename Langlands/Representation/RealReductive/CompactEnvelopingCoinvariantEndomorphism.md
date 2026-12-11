# Equivariant endomorphisms on nilradical coinvariants

`endomorphismAlgebra` is the centralizer of the compact group and complex Lie
algebra actions on compact enveloping induction. Its elements preserve the span
of the nilradical images, which gives the algebra homomorphism
`coinvariantEndomorphism`.

For a group of inner type, central enveloping operators commute with the
compact action because compact adjoints fix each central element. The
commutation with the Lie action follows from centrality in the enveloping
algebra. An equivariant endomorphism commutes with every enveloping operator,
by induction on products and sums of Lie generators. Thus the enveloping
centre gives scalar multiplication on both the endomorphism algebra and
the coinvariants, and `centerLinearCoinvariantEndomorphism` is an algebra
homomorphism over this centre.

These are the two endomorphism actions compared in Wallach,
*Real Reductive Groups I* (1988), §3.5.9, pp. 90–91.
