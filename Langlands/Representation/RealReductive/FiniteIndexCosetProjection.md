# The identity coset of a finite-index induction

Let $H=G^\circ\le U\triangleleft G$ and suppose $G/U$ is finite. The map
`compactQuotientMap` from the maximal compact $K$ onto $G/U$ is surjective
by `compactCartanIdentityComponent`, since every component meets $K$.
`compactQuotientSection` chooses representatives independently of the inducing
representation.

`GKModule.CosetFiber` identifies a module for $H$ with the image of a coset
projection on a module for $G$. Both maps respect the Lie actions under the
canonical identification, and they intertwine $K\cap H$. The composite on
the full module satisfies `IsCosetProjection`.

`exists_cosetFiber_finiteIndex` derives such data from an isometric finite-index
induction model of an admissible Hilbert representation. The inducing action on
$U$ must restrict to the given admissible representation of $H$. Compressing
the compact action to the fiber then gives the original inducing action on
$K\cap U$.

The construction uses `finiteIndexInducedIdentityInclusion` and
`finiteIndexInducedIdentityEvaluation`, with inverse corrections for the
representative of the trivial coset. The first map descends by
`componentHarishChandraMap`. For the second, the span of the smaller compact
orbit lies in the image of the span of the full compact orbit. Admissibility
identifies compact-finite vectors with the Harish-Chandra space. Intertwining
exponentials gives the Lie action identity by differentiating and extending
complex linearly. A group element outside $U$ moves support off the identity
coordinate, so evaluation vanishes. Finally,
`finiteIndexInduced_sum_identityProjection` gives the sum over compact
representatives by the independence of `quotientConjugate` from the choice of
representatives. The isometry transports these identities to the given model.
