# The finite prime-local action scheme over ordinary polarized moduli

Over a locally Noetherian scheme equipped with a map to the spectrum
of the prime-local coefficient ring, fix an ordinary polarized full-level
datum of degree \(d^2\) with \(d>0\). `primeLocalOrdinaryActionLocus` uses its relative
endomorphism scheme and its natural comparison on locally Noetherian
tests. It imposes the actual integer-order relations, Rosati compatibility,
and the prime-local determinant condition. The relative action
classification identifies its points over a test with actions on the
pulled-back ordinary datum.

`primeLocalRelativeActionLocusBaseChangeIso` compares this construction
across a morphism between locally Noetherian bases. The polarized
isomorphism between the direct and successive pullbacks intertwines their
endomorphisms. Both equations are invariant under this isomorphism, so
transporting the action induces an equivalence on the subtypes of
compatible actions. This equivalence commutes with restriction of the
actions. The adjunction for the over categories and Yoneda on locally
Noetherian tests give the isomorphism of schemes.

Finiteness is local on the target. On the affine opens that frame the
cubic direct image, the base change is isomorphic to the finite action
locus for the corresponding cubic graph presentation. This proves
`primeLocalOrdinaryActionLocus_isFinite`.

The construction is the relative part of Kottwitz's ordinary moduli
argument in *Points on Some Shimura Varieties over Finite Fields* (1992),
§5, p. 391.
