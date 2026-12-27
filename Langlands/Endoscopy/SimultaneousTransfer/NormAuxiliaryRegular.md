# Auxiliary lifts and the common rows of a Levi

For the norm charts and induced central extensions of
[GeometricNorm](GeometricNorm.md) and [Auxiliary](Auxiliary.md),
`Auxiliary.strongLift` embeds the inverse image of the strong norm locus
into the regular auxiliary points. It retains the underlying rational
point. The construction works in characteristic zero and requires no
rational source match. It is a consequence of the geometric norm axioms,
used here for the matching and Levi comparisons of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.1.8–10
pp. 11–14, I.3.2–4 pp. 59–63 and I.4.11 pp. 95–96
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

## Centralizers

Let $q$ be an auxiliary point and $\delta$ its projection. By
[NormTargetRegular](NormTargetRegular.md), the full fixed group of the
adjoint action at a strong $\delta$ is a torus. Its inverse image under the
auxiliary projection is a closed torus by
`CentralQuotient.preimage_isTorus` in `Stabilization.Geometric.Descent.CocharacterLift`.
The projection intertwines the two adjoint actions. Hence the fixed subgroup
at $q$ lies in that inverse image on every test scheme.

Over the algebraic closure the action at $q$ becomes conjugation by some
$s$. Since $s$ centralizes itself, it belongs to the inverse image torus.
Commutativity then gives the reverse inclusion, so the torus equals the
full centralizer. Any larger torus containing it would also centralize
$s$. The proof expresses this maximality by comparing the two representatives
of the centralizer functor. The geometric criterion from
[TransitionDensity](TransitionDensity.md) now gives a regular model over
the original field, proving `Auxiliary.regular_of_strong`.

## Common rows

Under `LeviMatching.Forward`, a regular auxiliary Levi point $p$ belongs to
`W.commonRows N n` exactly when its projected point, embedded downstairs
in the ambient group, is a strong norm for $N$. This is
`LeviMatching.Forward.commonRows_iff`. Indeed, the projection is semisimple,
so [LeviStrong](LeviStrong.md) supplies the Levi strong norm condition.
The preceding lift argument supplies regularity of the embedded auxiliary
point. The converse is part of the definition of common rows.

For an aligned rational normalizer, `Forward.normalizer_common` applies
this criterion and [NormalizerNorm](NormalizerNorm.md) to either side of
a pair of projected points related by the target chart isomorphism.
`LeviMatching.pairAction_of_aligned_normalizer` constructs the action of
[PairAction](PairAction.md) assuming forward matching, alignment, preservation
of relative factors with the transition weights, and one absolute comparison
when the moved locus is nonempty. The latter comparison includes the inverse
of the source character evaluated at the normalizer element.
