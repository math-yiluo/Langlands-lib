# Levi comparisons from charts and the Weyl action

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.4.12, (1) and (2), p. 97, compares a sum over elliptic
coordinates of a Levi with the corresponding ambient pair coordinates.
This module gives a sufficient criterion for the `LeviCosets` comparison
used for these summands. The grading is `LeviTowers.chartGrading` and
the family has the symmetries supplied by `LocalFamily.Transitions`.

## Orbits

For a proper label $p$, let $W$ be its twisted Levi Weyl group and $M$
the local family for the Levi. `EllipticOrbits` gives an action of $W$
on `M.Ell`, a constant label $i$ on each orbit, a point $b_i$ above each
pair label $i$, and transporters $t_e$ carrying $e$ to $b_i$ when $e$
has label $i$. A stabilizer element of $b_i$ must have a rational
normalizer representative whose source chart occurs in a pair
automorphism. By `weyl_of_source` it belongs to the image $H_i$ of
`lowerWeyl`. For any $w$ take $e=w^{-1}b_i$. Then $wt_e^{-1}$ fixes
$b_i$, so $w$ belongs to $H_i t_e$. This proves `EllipticOrbits.cosets`
without requiring that the transporters be unique or that every element
of $H_i$ fix $b_i$.

## Cuspidality and comparison

`LeviChartRows` uses equality of the Levi source space in both lists,
including its orbital data. `SourceSpace.relabel` transports quotient
classes along this equality. Assume source coherence, the row laws,
semisimple descent, the tower source charts and membership of $p$ in
the representative set. The proper source list of $M$ must be a
`LeviCover`. Then `kernel_iff` identifies the tower joint kernel with
cuspidality for $M$ by expressing both as elliptic support on the same
source. `SourceCharts.weyl_preserves` gives stability of this kernel.
By `mem_chartCusp` taking invariants gives precisely the graded piece.

For each $e$ the stable comparison uses a `StableSpace.Change` to the
pair coordinate. The deeper charts of that pair must cover the
noncentral fixed cocharacters downstairs. `Covers.le_elliptic` gives
elliptic support for any class in their joint kernel. Properness of the
relevant and irrelevant charts of $M$ downstairs now gives cuspidality
after pullback by `Change.pullback_cuspidal`. Intertwining of symmetries
on tests modulo the stable kernel gives fixedness by
`Change.pullback_fixed`.

`LeviChartRows.cosets` combines the results with individual matching
identifications for the chosen transporters and changes of auxiliary
data. Given compatibility of the ambient family, `LeviCosets.rows`
then gives the comparisons between different elliptic labels. The
geometric action, its lifts, the individual identifications and the
chart hypotheses remain inputs. No image equality is assumed.
