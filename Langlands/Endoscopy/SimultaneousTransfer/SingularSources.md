# Closed source locus for singular matching

For local matching data $A$ over a characteristic-zero nonarchimedean
local field, `A.singularSources` is the first projection of
`A.singularPairs`. It is invariant under rational twisted conjugation.
Indeed the map conjugating just the source coordinate is continuous and
preserves regular matching pairs by conjugation invariance of the norm
relation and regularity of any source related to a strong target. It
therefore preserves the closure and leaves the target unchanged. Every
point in the projection is irregular by `irregular_of_singular`.

## Why the projection is closed

`notMem_singularSources_iff` describes the complement at a source point
$p$. There must be a single compact regular source set $S$ such that for
all $q$ sufficiently close to $p$, every regular matching pair $(q,y)$
has $y$ in the norm region of $S$.

Suppose first that $p$ lies outside the projection. Choose a compact
neighborhood of $p$. By `boundedNorm`, all targets of regular pairs
above this neighborhood have representatives up to geometric conjugacy
in a compact set $K$. The points $y$ in $K$ with $(p,y)$ in the closure
of regular pairs form a compact set of strong points. They lie in the
closure of the matched locus and are therefore matched. By
`compact_lifting` choose $S$ so that the interior of its norm region
contains this compact set. The tube lemma separates $p$ from the rest
of $K$ in the closed pair relation, giving a neighborhood of $p$ where
the representatives all lie in that interior. Geometric invariance gives
the required bound on the original target points.

Conversely, such a local bound puts every target in a limiting pair over
$p$ in the closure of the norm region of $S$, hence in the strong locus
by `closure_normRegion`. This neighborhood condition is open in $p$,
proving `isClosed_singularSources`.

## Simultaneous equations

Suppose a source test vanishes on the singular source projection of each
elliptic occurrence in a local family. `LocalFamily.bounded_of_vanish`
then follows by the single-datum criterion `LocalMatching.bounded_of_vanish`.
Assuming `RowLaws`, `LocalFamily.Compatible` and `SliceVariation` at the
elliptic occurrences, `full_auxiliary_of_vanish` applies the linear choice
of `BoundedFamilies`. It gives compatible auxiliary tests satisfying the
elliptic and all proper Levi matching equations, with the elliptic tests
supported over the strong loci. No lower variation hypothesis occurs.
The conclusion is conditional on those analytic and compatibility inputs.

These are derived results for Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, I.4.11(i), pp. 95–96.
