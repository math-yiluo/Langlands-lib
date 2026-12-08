# Unipotent lifts through finite central coverings

Let \(F\) be a number field, \(G\) an affine group scheme over \(F\), and
\(i:U\to G\) a closed unipotent subgroup with \(U\) locally of finite type
over \(F\). For a finite central covering \(\pi:E\to G(\mathbb A_F)\) and
a rational splitting \(\sigma\), `CoverUnipotentLiftStatement` asserts
that there is a unique continuous homomorphism from the image of
\(U(\mathbb A_F)\) to \(E\) lifting the inclusion and agreeing with
\(\sigma\) on the intersection with the ambient rational subgroup.
`coverUnipotentLift` proves the proposition.

The proof uses nilpotence of the adelic points and
`IsUnipotent.exists_powHomeomorph_affinePoints` for their positive power
maps. This gives both bijectivity and preservation of the neighborhood
filter of the identity. Applying
`IsFiniteCentralCovering.existsUnique_lift_of_powers` to the adelic map
from \(U\) to \(G\) gives a continuous lift. The continuous multiplicative
equivalence from \(U(\mathbb A_F)\) onto its image transports this lift
and its uniqueness.

For rational compatibility, put \(n=|\ker \pi|\). By
`unipotentPointPowers`, every point of \(U(F)\) is the \(n\)th power of a
rational point. The two lifts of this root, one from the adelic lift and
one from \(\sigma\), differ by a central element killed by the \(n\)th
power. Their \(n\)th powers agree. The closed-subgroup rational
intersection lemma `rational_mem_adelicPoints_range_iff` identifies
every rational point of the adelic image with a point from \(U(F)\).

`IsFiniteCentralCovering.existsUnique_parabolicUnipotentLift` applies
the result to the composite of a parabolic unipotent radical with its
parabolic inclusion in \(G\). This gives the canonical lifting of the
adelic unipotent radical from Mœglin–Waldspurger,
*Spectral Decomposition and Eisenstein Series*, §I.1.3 (3), with
compatibility with the rational splitting from §I.1.3 (1).
