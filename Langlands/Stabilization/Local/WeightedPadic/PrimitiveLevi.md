# A measured Levi from a fixed cocharacter

`Support.Confines` records three relations between the discrete inducing data $(M,\sigma)$ and a measured twisted Levi with underlying group $L$. The image of $M$ lies in that of $L$ on every test scheme. Every rational conjugation preserving the inducing data belongs to the image of $L(F)$. The twisted conjugation at the prescribed origin of the chart carries the inducing data to their character twist.

`smaller_levi` proves that when `Rigid` fails for a discrete embedding of an irreducible tempered pair with admissible character, some such measured Levi has strictly smaller Lie dimension than the ambient group. The statement concerns the support and leaves the representation of $L(F)$ unspecified.

## Constructing the measured Levi

The construction in `measured_levi` adapts `EllipticLeviProof` to an arbitrary cocharacter $\chi$ fixed by $\operatorname{Int}(g)\theta$. It keeps the parabolic and centralizer range equalities. `MW.ParabolicPair.exists_of_cocharacter` gives a parabolic pair representing the dynamic parabolic and centralizer. The fixed-point equation on every test scheme puts $g$ in the simultaneous twisted normalizer by `normalizes_of_fixed`, and `origin_iff` supplies the restricted automorphisms.

For the coordinates, identify the geometric radical with the dynamic unipotent subgroup. Left multiplying the origin by a Levi point preserves the fixed-point equation, so the resulting automorphisms restrict to the radical. The compact factor comes from `rationalIwasawaCompactExistence` and the dynamic parabolic Iwasawa decomposition. The Levi and radical components of each parabolic point give the required factorization. The chart of `EllipticRealization.Presentation` then admits product Haar measures for the specified ambient and Levi measures. Its locally constant modulus gives the parabolic chart. Finally `EllipticRealization.measured` provides the convergent source and compatible restriction measures, with the Levi character obtained by restriction.

## Application to the support

`twisted_symmetry` supplies the first clause of rigidity. Thus its failure gives a central cocharacter of $M$, fixed by all support symmetries, with noncentral ambient image $\chi$. Take $g$ from `twisted_transport`. The fixed condition for that transport gives precisely the hypothesis of `measured_levi`. Centrality in $M$ puts the image of $M$ in the dynamic centralizer. For an ordinary stabilizer the same fixed condition says conjugation by its rational point fixes $\chi$, so that point lies in the centralizer. The original twisted intertwiner gives the last clause of `Confines`.

If the closed inclusion of this centralizer were an isomorphism, every point on every test scheme would commute with the image of $\chi$. This contradicts noncentrality. The strict dimension bound now follows from `Lie.dimension_lt_of_proper_closedSubgroup`.
