# Realizing a finite power by a disjoint union

For a scheme map $p:Z\to X$, `UnitPower.copies p n` is the map from the coproduct
of $n$ copies of $Z$ to $X$ induced by $p$ on each summand. The construction uses
`Fin n` so the index lives in a fixed universe. The hypothesis `PowerCoordinates J K I`
allows $I$ in any universe.

`finite_copies` proceeds by induction on $n$. The empty coproduct is initial,
hence empty. Its map is a closed immersion and therefore finite. For the successor,
`extendCofanIsColimit` realizes the coproduct as the binary coproduct of one copy
and the previous coproduct. Under its comparison isomorphism the map is the binary
coproduct descender of two finite maps, which is finite.

For a test scheme $T$ over $X$, `testColimit` applies universality of finite
coproducts of schemes to identify $T\times_X\coprod_i Z$ as a coproduct of the
schemes $T\times_X Z$. Applying the universal property with target the spectrum
of the Laurent ring and using `Gm.unitsHomEquiv` gives `unitsCopies`. On each
component this sends an invertible function to its restriction along the inclusion.
The formula proves multiplicativity and naturality because the inclusions commute
with change of test scheme.

`PowerCoordinates.iso` compares $K$ with the canonical power of $J$.
`piPointsEquiv` computes the points of that power. Reindexing by the equivalence
from `Shrink I` to `Fin (Fintype.card I)` and applying the given `UnitRestriction`
in each coordinate gives `components`. Composing with the inverse of `unitsCopies`
gives `restriction`, which exhibits $K$ as the group of units on the disjoint union.
These arguments also apply when $I$ is empty.
