# A simultaneous transfer diagram in local coordinates

The indexing follows Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.3.2–4 pp. 59–63 and I.4.11–12
pp. 95–97 (`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF
SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The construction specializes [Comparison](Comparison.md) to the orbital
quotients of [LocalCoordinates](LocalCoordinates.md).

## Indexing and data

`LocalFamily` uses a single nonarchimedean local field. It takes
an ambient twisted space and specified Levi spaces, finite indexing
sets for elliptic data and extended pairs, the top embedding and all
specified relevant and irrelevant occurrences. Every extended index is
covered by a top or a relevant occurrence. The label of a top index is
`none`. Each relevant occurrence has a proper Levi label. All occurrences
of the same pair use the same stable space, the same label and one set
of normalized matching data for that label. The family supplies the
local groups and the choices of representatives and identifications.
It does not assert that an arbitrary family exhausts the endoscopic
classification of its source.

With `DescentLaws` in characteristic zero, `LocalFamily.diagram` uses the
orbital and stable tests, the constant term maps induced by the integrals,
and the subgroups induced by the given symmetries. `rows` uses the
normalized coefficient family in each elliptic coordinate. `covers` and
`determination` give coverage and detection by the regular rows.
`TopExists` and `LowerExists` are separate individual test matching
conditions. Given the latter, `layers` uses the induced individual
transfers on the proper pairs. `Grading` supplies degrees, representatives
and subspaces for the induction of [Filtration](Filtration.md). It
does not impose any image equality.

## Row comparison

`DescentLaws.of_classes` combines [auxiliary orbital descent](AuxiliaryOrbit.md)
and [pairing of stable transversals](TransitionClass.md) with
`DescentLaws.of_restriction`. It requires stable class restriction,
stable separation, density for paired and strongly regular points, and
local constancy of the stable orbital integrals.

`RowLaws` adds uniqueness of the geometric norm class, rational class
descent, the full centralizer and discriminant identities, and density
for common and ambient rows to the descent laws. `RowLaws.of_descent`
supplies geometric uniqueness by [norm class uniqueness](NormClass.md)
and the discriminant identity by [`sqrtDiscriminant_conj`](StableCovariance.md).
Its other inputs are the descent laws, rational class descent, the full
centralizer identity and both density assertions.
`LocalFamily.Compatible` records the following geometric and normalization hypotheses.

* All top symmetries satisfy [Transition.Normalization](TransitionRows.md).
* Each relevant occurrence meets the matching and factor conditions in
  [LeviMatching.Compatible](LeviMatching.md). For each allowed symmetry
  at that pair there is a source normalizer and induced permutation
  satisfying [LeviMatching.PairAction](PairAction.md), with the inverse
  character convention specified there.
* At each irrelevant occurrence all ambient matching sets on the common
  regular locus are empty.

The three lemmas `LocalMatching.top`, `relevant` and `irrelevant`
apply the corresponding comparisons to the maps defined on classes.
The first uses the symmetry evaluation law, the second also uses the
two constant term evaluation laws and `orbitalCharacter`, and the third
uses the stable restriction formula and [empty rows](Irrelevant.md).
`LocalRowComparisonStatement` asks for the combined `Layers.RowComparison`
for every such compatible family, grading and lower matching input.
It does not require top transfer existence.
