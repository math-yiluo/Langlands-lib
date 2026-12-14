# Simultaneous elliptic replacement of local tests

`KPComparisonPair.HasEllipticSupport` says that at the second auxiliary place
(condition `Q`), the linear test is supported on the regular elliptic set and
the covering test on its inverse image. This strengthens the regular support
and nonelliptic orbital vanishing conditions in `KPTraceComparisonStatement`.

For positive rank in characteristic zero and a cover topology arising from a
local splitting, `KPComparisonPair.exists_elliptic_replacement` produces a pair
with this property whenever the two auxiliary places are distinct (`Q → ¬ P`).
The pair satisfies the same matching and auxiliary conditions and preserves
all irreducible admissible linear traces and all admissible covering traces
with the specified genuine character, for every Haar measure. Representation
spaces in the joint assertion belong to `Type`, as in the trace comparison.

When `Q` fails, take the initial pair. When `Q` holds, use
`KPComparisonPair.ellipticCut`. On the linear group the orbital integral of
the removed part is the original orbital integral multiplied by the indicator
of nonellipticity. It vanishes on all regular semisimple orbits, so
`BaseChange.traceVanishingOfOrbitalIntegrals` gives the linear trace identity.
The covering trace identity is `kpTrace_cover_character_ellipticCut` from
`KPTraceCoverCutTrace`. Both arguments use the same test replacement for every
representation.
