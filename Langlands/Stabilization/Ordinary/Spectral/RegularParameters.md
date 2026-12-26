# Regular parameters for the proper spectral measure

Arthur, *A stable trace formula I*, §3, pp. 45–46, (3.11)–(3.12),
and §10, pp. 144–146, Proposition 10.7, motivate the following
auxiliary question. When can trace integrals on the proper inducing
families determine a pointwise coefficient, even at a singular label?
This module gives a conditional criterion on the ordinary side.

## Images of conull sets

`ScalarLocalization.image_full` applies to an almost everywhere
measurable map between standard Borel spaces with an s-finite measure
on the source. The image of any conull set contains a measurable set
of full pushforward measure. The image itself need not be Borel.

First take a finite measure, a measurable map and a measurable conull
set. Choose compatible Polish topologies. Let $B$ be a measurable hull
of the complement of the image for the pushforward measure. If $B$
had positive measure, the graph over the conull set with second
coordinate in $B$ would have positive graph measure. It would contain
a compact subset of positive graph measure. Its second projection
would then be a Borel subset of $B$ of positive pushforward measure
lying wholly in the image. This contradicts the hull's intersection
formula. The complement of $B$ gives the required set.

For the general case take an equivalent finite measure and a measurable
representative of the map. Inside the given set take a measurable conull
subset where the maps agree. The finite case applies there, and absolute
continuity and almost everywhere equality transfer its conclusion back.

## Regular branches

For a `UnitaryExpansion` $E$, `good` selects twists at which the
constituent multiset is the singleton chosen by the branch and the
outside weight satisfies the regular Weyl comparison. The two
almost everywhere conclusions in the expansion give `good_ae`.
`Parameters` takes the disjoint union of these subspaces over all
proper Levis and discrete inducing classes. `label` sends a parameter
to its branch class. Different parameters may have the same class.

The given coordinates identify each relative twist space
homeomorphically with a finite dimensional real subspace, giving
Polishness and σ-compactness. Its Haar measure is σ-finite. The
parameter space is second countable by countability of the indexing
sets and passage to subspaces. Assuming the ambient classes are
standard Borel, `carrier` applies `image_full` on each axis and takes
the countable union. This works without assuming measurability of
`good`. The measure is the sum from (3.11) with the ambient Levi
omitted, retaining the factors `measureWeight` and each axis Haar
normalization.

## Conditional recovery

`SeparationOnOrbits` requires a detecting ordinary test for each
regular label with continuous induced trace on every proper axis.
It also requires each distinct pair of regular labels to be separated
by a measurable, essentially bounded real scalar acting on ordinary
tests, continuous upon pullback to every good subspace. On those
subspaces the full induced trace equals the branch trace by the
singleton condition. Thus both continuities pass to the disjoint
union. `separation` restricts detection and separation to the
measurable carrier. `localized` uses the resulting generators to
obtain test localization.

`recover_on_orbits` applies `UnitaryExpansion.recover`. It assumes
nontrivial proper twist spaces, the fibre models and finite profiles
on proper Levis, and a continuous family with generic Weyl comparison
whose proper trace integrals exist and equal $E$'s induced term for
every test. Its proper coefficient agrees **everywhere** with the
ordinary spectral coefficient minus the diagonal. Measurability of
the ambient discrete set follows from countability. Construction of
separating operators and identification of an endoscopic family with
these properties remain separate mathematical inputs.
