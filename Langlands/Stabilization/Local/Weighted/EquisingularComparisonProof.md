# Lifting by cutting tests and moving stable classes

`equisingularComparisonLaws` proves `EquisingularComparisonLaws` of the
module `EquisingularComparisonStatement`. The proof follows the lifting argument
of Mœglin–Waldspurger, vol. 1, II.2.8–10, pp. 271–274, with a direct
separation argument for the specific open locus used there.

## Stable detection

Choose a Schwartz–Bruhat function representing the invariant test class. For each
regular Levi point $p$, `genericRegular` supplies a central cocharacter
whose translates of $p$ are ambient-regular outside finitely many
parameters. `goodParameter` chooses such a parameter with the translated
test equal to the original test. Write $z$ for its image.

The neutral centralizers at $r$ and $zr$ agree since their adjoint
automorphisms agree. The identity on their points preserves the torus
measures by the hypothesis `StableSource.tori` with conjugator $1$.
Thus `CentralTranslation.source_orbital` identifies the normalized orbital
value at $zr$ with that at $r$ on this test. Translating every representative
of the stable class of $p$ gives a transversal at $zp$. `same_sum` compares
it with the chosen transversal by a bijection. Coherence and triviality
of the character remove the rational conjugation factor. This proves
`stable_detect` without a continuity hypothesis on stable sums.

For an ambient-regular $p$, `LeviCoordinates.corresponds_regular` places
each representative of its stable class in the ambient-regular locus.
Consequently its stable sum belongs both to `regularGeom L` and to the
stable dual, by `sourceStabilityLaws`.

## The lift

Fix a neighborhood $U$ and a distribution $T$ over the semisimple set.
The image under $g$ of the span of the indicated rows in $U$ is finite
dimensional. By the double annihilator identity, it suffices to show that
$T$ kills every test $f$ annihilating that image. Intersect $U$ with a
neighborhood on which $g(r_p)(f)=r_p(f)$. Cut $f$ by the indicator of this
intersection. This preserves the value at $T$ because the cut contains
the entire prescribed support. Inside the cut the regular values vanish
by the choice of $f$, and outside they vanish by the cutoff formula.
In the invariant case `leviSeparation` kills the cut test. In the stable
case all representatives are on the same side of the cut. `stable_detect`
places the cut test in the stable kernel, which the stable $T$ kills.
This gives the two lifts of II.2.1–2, pp. 260–262, for these rows.

## The two conclusions

For each ambient test intersect the neighborhoods in the two equisingular
expansions. The difference of the two integrals vanishes on the images of
the regular generators by regular comparison, hence on their linear span
and thus on all distributions over the class. For stability take an ambient
test in the stable kernel and apply the same span argument to the single
stable integral. The coordinate equivalences in `sourceStabilityLaws` return
both conclusions with the Haar lines restored. These deductions use the
expansion and regular hypotheses of `EquisingularComparisonLaws`.
