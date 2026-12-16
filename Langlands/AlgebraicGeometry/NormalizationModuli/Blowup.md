# Realization of numerator ideals by blowups

For ideals $J,I$ on a scheme $X$, `IsNumeratorIdeal J I` means that $J$ is
an effective Cartier ideal and
$$
J\subseteq I,\qquad I^2\subseteq JI.
$$
The reverse inclusion $JI\subseteq I^2$ already follows from $J\subseteq I$.
`isNumeratorIdeal_iff` identifies these conditions with existence of an affine
map to $X$ bounded by $J$ with numerator ideal $I$ in the sense of
`NormalizationModuli.BoundedMap`. The construction works over arbitrary
schemes. `IsNumeratorIdeal.finite_blowup` proves finiteness of the resulting
map when $I$ is finitely generated on every affine open of $X$.

## Construction

Necessity follows from `IsBoundedMap.cartier`, `le` and `sq`. For sufficiency
use the blowup of $I$ from `WeilConjectures.Blowup`. On an affine open with
ring $A$ where $J=(d)$ for a regular $d$, the standard chart $D_+(dt)$ is the
entire blowup over this open. Indeed, for $a\in I$ there exists $c\in I$ with
$a^2=dc$. In the Rees algebra this gives $(at)^2=(dt)(ct)$, hence
$D_+(at)\subseteq D_+(dt)$. The opens on the left cover by the degree-one
description of the Rees algebra. `basicOpen_reesX_eq_top_of_sq` proves this
calculation, and `blowupChart_opensRange` identifies the chart's image in the
global blowup with the inverse image of the entire affine open.

The chart algebra identifies with $A[I/d]$ via the homogeneous localization
comparison in `WeilConjectures.Blowup.Affine.ChartAlgebra` and
`coordinateAlgebra_eq_chartRing` from `BlowupChartProof`. This identification
respects the map from $A$. The chart immersion thus exhibits an affine inverse
image. Computing its map on sections gives an isomorphism carrying the section
map of the blowup to $A\to A[I/d]$. Transporting `isBounded_coordinateAlgebra`
across this isomorphism proves the required bound. The affine inverse images
on this cover suffice for affineness of the morphism. Finally, the blowup of a
finitely generated ideal is proper by `WeilConjectures.Blowup.Proper`. An
affine universally closed morphism is integral, and local finite type then
gives finiteness.
