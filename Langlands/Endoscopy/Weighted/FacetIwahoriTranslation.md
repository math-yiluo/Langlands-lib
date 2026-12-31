# Translation lifts via heights in the minimal Levi

Let $M$ be a chart restricted to the minimal roots of the transport $t$.
Restriction preserves the character action. Consequently every root of $M$
vanishes on the restricted invariant directions. Taking the minimal roots
again therefore leaves the root set unchanged, and the inertia relations,
the test characters and the resulting set of translations are unchanged.

`Chart.Restricts.exists_height_direction` applies `restrictedHeightStatement`
to the negative rational-character valuation of a point $m$ of $M$. The
resulting rational direction $l$ evaluates to the heights of $m$ on all
rational characters of $M$.

`Chart.Restricts.translation_lifts` assumes the height image characterization
and preservation of geometric bounds in this restricted chart, along with
`SubsystemBoundsStatement`. For an allowed translation the height image
gives a point $m$. Conversely the direction attached to each $m$ by the
preceding construction is allowed by the same height image characterization.
Since $l$ vanishes on the minimal roots, adding $l$ does not change the split
bounds in $M$. Their preservation by $m$ and the height identity give
`Carries` in $M$. The subsystem bound comparison and restriction of
characters give `Carries` in the ambient chart at every position. Both
directions keep the original height identity in $M$.
