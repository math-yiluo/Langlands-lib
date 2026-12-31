# The two surviving terms in the compact defect

`realDefectLink` proves [RealDefectLinkStatement](RealDefectLink.md).
It follows the opening argument of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 2, IX.8.3, p. 1116. The authors return
to IX.7.4(1), pp. 1107–1108, dropping (Hyp), the comparison of the two
invariant integrals at the given pair. This leaves an extra term at the
ambient group.

## Subtraction on a presentation

Fix a presentation $d$, its transfer $\gamma=T d$ and a test class $f$.
Write $R_i$ for `D.S.row γ i` and $E_i(v)$ for the sum over $e$ of
`(D.X d f e).lower i v`. Let $c_i,c'_i$ denote the ordinary and
endoscopic compact theta maps. Applying the first two conclusions of
`RealGeometricComparisonStatement` with the coordinates and fibres of
`Links` gives

$$
  \operatorname{compactDefect}(d)(f)
   = \sum_i \bigl(E_i(c'_i f)-R_i(c_i f)\bigr).
$$

By `Induction`, $E_i=R_i$ below the top and $c'_i=c_i$ above the bottom.
Remove the bottom summand. It equals $R_\bot(c'_\bot f-c_\bot f)$ by
linearity. Since the Levi is proper, the top still occurs in the remaining
sum. Every intermediate summand vanishes by both comparisons.

At the top, `RealIntegralDatum.Fibres` identifies each endoscopic term
with the corresponding first invariant integral. On the ordinary side,
`RealLeviSlots.top` leaves just the ambient group in each component.
`Coordinates` reads the compact inclusion there, so `RealIntegralLinkStatement`
identifies the resulting row with `D.S.ordinary γ` at $f$. The top
subtraction is therefore the invariant defect, with the same sign as the
compact subtraction. Putting the two terms together gives

$$
  \operatorname{compactDefect}(d)(f)
   = R_\bot(\operatorname{thetaDefect}(f)) + \operatorname{defect}(d)(f).
$$

When $\gamma$ is the embedding of a regular distribution $\delta$ on
component $p$, `Support` identifies $R_\bot$ with the chart evaluation at
$\delta$. This proves `ComponentLink` on every such presentation.

## Descent and the compact bound

Assume `InvariantDescends`. Presentations with the same transfer have
equal sums of first invariant integrals. The ordinary invariant integral
and the bottom row already depend only on $\gamma$. The identity thus
gives equality of the compact defects at every $f$, hence equality as
linear forms.

Fix $f$ and $p$. For each endoscopic datum $e$, `RealFirstIntegralStatement`
gives a compact set $H_e$ controlling its first compact integral at $f$.
`RealComponentChart.Matches` applied to this family gives a compact set
$B$ on component $p$. Every regular $\delta$ avoiding $B$ admits a
presentation of its embedding in which all the endoscopic distributions
avoid their respective $H_e$. Here avoidance means that the distributional
support misses the twisted conjugates of the set.

Apply `RealCompactIntegralStatement` with the ordinary weighted bound
from `Support` to the chosen representative of the restriction of $f$ to
$p$. This gives a second compact set $K$. If $\delta$ avoids $B\cup K$,
it avoids both sets by `avoids_subset`. Change to the presentation supplied
by matching, using the independence just proved. All its first compact
integrals vanish. In `realComponentSum`, the projection to $p$ is $\delta$
by `here`, so its term vanishes by the bound for $K$. Every other
projection is zero by `away`, and linearity in the distribution kills
those terms. Thus $B\cup K$ works for every presentation, as required by
`CompactBound`. Constructing a compact representative by local orbital
realization and a partition of unity is a further step of IX.8.3.
