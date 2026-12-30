# The common maximal torus and ambient Weyl representatives

In the calculation of the constants in Arthur, *A stable trace formula II. Global descent formulas*, §3, pp. 40–41, the Weyl group of the descendant acts through the ambient Weyl group. We prove the existence of ambient representatives on the same dual torus for a rational point `x`, a representation `i` of its full point centralizer by a connected reductive group `I`, and an `EllipticPresentation x`. The ambient group is separated. This treats the case in which the full centralizer is connected.

## Choice for the centralizer

`EllipticPresentation.centralizerChoice` uses the same torus with the factorization through `i` and the chosen simply connected derived cover of `I`. Maximality was proved by `EllipticPresentation.maximal`. The dual centre embedding is definitionally `descendantInTorus`. For a connected reductive ambient group over a number field, `centralizer_elliptic` follows by taking a fixed cocharacter of the preimage torus in this cover. Its image in the common lattice vanishes in the centralizer fundamental group by the quotient description, hence also in the ambient fundamental group by functoriality. Ambient ellipticity gives zero by `fixed_zero`, and the coroot map is injective.

## Weyl transformations

`Represents.normalizes` uses the representative and its inverse to prove normalization of the torus image. For `Represents.geometric`, diagonalize the torus embedding and apply `exists_latticeEquiv_of_conj` to the inverse matrix. The resulting cocharacter equivalence is induced by an automorphism of the geometric split torus. Its dual pullback is precisely the original matrix action. The comparison property of the dual model supplies a geometric conjugator.

`ambient_conjugation` maps this geometric conjugator along the centralizer inclusion, using naturality of inner automorphisms. The comparison property in the ambient dual model then gives `ambient_lift`. Injectivity of the centralizer torus embedding identifies the two transformations on all torus points. This argument only compares the actions on the torus.
