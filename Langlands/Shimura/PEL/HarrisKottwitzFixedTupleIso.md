# Isomorphisms of tuples at a fixed point of a Harris correspondence

In Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer.
Math. Soc. 5 (1992), §16, p. 429, the two legs of a Frobenius–Hecke
correspondence agree at a point precisely when its Frobenius-twisted object
admits a prime-to-\(p\) isomorphism to the translated object that respects the
polarization up to a prime-local unit, the algebra action, and the tame level.

`IntegralRepresentation.FixedTupleIsoStatement` expresses the
representability step for a connected locally Noetherian test scheme. The
second leg is precomposed by an endomorphism of the test scheme. For a
representative of the class at its sole connected component, the isomorphism
goes from the pullback of the second translated tuple to the first translated
tuple. The target level is required to be sufficiently small.

`IntegralRepresentation.levelMap_eq_precomp_iff_existsUnique_iso` transports
equality of the two morphisms along the representing isomorphism. The Yoneda
formula for level maps gives translation of classes, and naturality gives
componentwise pullback. Equality of the resulting quotient classes is
equivalent to an isomorphism of the translated tuples. The uniqueness theorem
for a sufficiently small tame level applies to this isomorphism. Conversely
the isomorphism gives equality of the two classes at the sole component,
hence equality of the two morphisms.
