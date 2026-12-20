# Character coordinates and Arthur weights over an extension

Let $K/F$ be an extension of nonarchimedean local fields and let $C,C'$
be local Levi data with the same based datum, Levi subset and action of a
common finite group. Suppose $E$ identifies the base changes of the ambient
group and Levi with the upper groups compatibly with the Levi inclusions,
as in `LeviExtension`.

`TorusAlignment C C' E` records a compatible identification of the chosen
Levi tori, a map from the spectrum of the upper separable closure to that of
the lower one over $F$, and compatibility of the two lattice frames. More
precisely, the upper weight of each abstract character is the extension of
the lower weight to the upper separable closure, expressed via the canonical
tower isomorphisms and the given torus identification. These data express
compatibility of the coordinates used by `LeviHeight.restrict`.

## Persistence of characters

The square for the inclusion of the torus gives `torus_character` by
`characterLattice.baseChange_torusCharacterRestrict`. Apply the upper weight
isomorphism to compare the two abstract characters. The formula
`LeviHeightProof.weight_restrict` expresses both restrictions as geometric
characters, and `towerCharacterOf_baseChange` and `towerCharacter_baseChange`
identify both extensions with direct base change. Thus `restrict_character`
proves that every lower rational character keeps its integral coordinate when
extended by `E.character`.

## Weights

Take families $U,U'$ in the same Euclidean frame. Each height space is
isomorphic to the common fixed flat. This gives equality of rational character
ranks by `ScalarParabolics.rank_height`, so the charts are paired by
`LeviExtension.chartEquiv`. In `lift_eq` the injectivity of lower evaluation
and persistence on the lower rational characters suffice to identify any
two lifts whose evaluations agree on those characters.

Suppose orders on $F$ are preserved and ambient integral points extend to
integral points. By `LeviExtension.Matches.height`, corresponding negative
Iwasawa heights agree on extended characters. Hence their lifts agree. The
sets of orthogonally projected vertices coincide by the bijection of charts,
so their convex hulls have the same Euclidean volume. Applying
`LocalLieFamily.weight` gives `weight_eq` for any two orbit labels at $g$ and
`E.point g`.

The definition `LieSumData.weightedUnit` multiplies this weight by an
indicator. `weightedUnit_eq` deduces equality of weighted units under the
additional hypothesis that the inverse translates of the chosen orbit
representatives satisfy equivalent membership tests in their Lie lattices.
