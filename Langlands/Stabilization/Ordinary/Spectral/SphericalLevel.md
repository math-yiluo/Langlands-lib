# Spherical levels in the projected test space

The passage from local to adelic tests in Arthur, *A stable trace formula
III*, §9, p. 131, uses extension by the prescribed units outside a finite
set of places. For the central projection of *A stable trace formula I*,
§3, (3.6), p. 40, `LevelCoverage` works with a fixed compact open of the
finite adelic group. This module identifies such a compact open for the
local choices in `AdelicLevels`.

Let $K$ specify the compact open subgroups $K_v$ at all finite places
and the compact open levels away from finite sets. At the empty set of
finite places the away group is the subgroup of the adeles trivial at
infinity. `SphericalLevel.finiteUnit` pulls its given compact open back
along the inclusion of the finite adeles. Openness follows by continuity.
`compact_finiteUnit` identifies the pullback with the image of that compact
open by the finite projection, using the splitting of the adeles.
`mem_finiteUnit` then reads the defining equality `K.away_eq` at the
empty set to obtain precisely the conditions $x_v\in K_v$ for all finite $v$.

For $V$ containing the archimedean places, `map_outsideLevel` identifies
the image in the full adelic group of the resulting `outsideLevel` with
`CanonicalSelectedTrace.outside` for the finite places in $V$. The two
membership tests agree since the coordinates in $V$ are the identity and
belong to every local subgroup. Injectivity gives `eq_outsideLevel_iff`.
Finally `enlarges` proves compatibility for every $V\subseteq W$ of this
kind. Projection to the outside of $W$ only replaces some coordinates by
the identity, and the inclusion back into the outside of $V$ retains all
local membership conditions.
