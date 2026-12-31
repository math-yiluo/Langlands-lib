# Prescribed jets outside Levi images and multiple contact

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.6.6 uses the codimension estimate of Corollary 6.3.6 together with transversality away from a prescribed disc. This module gives a sufficient condition for the geometric nonemptiness step for several discs. It separates the description of the excluded points from the two dimension estimates.

## Exceptional points

`KostantSection.SubsystemImage` allows a point in the image of a morphism from a split section space over the ground field. The smaller pinning has the same rank and its roots are in bijection with a proper subset stable under negation. The morphism need only be defined over the field. For a split target, good characteristic for both pinnings, and a nonnegative twisting degree greater than $2g-2$, `SubsystemImage.parametrized` applies `image_bound` to give an affine parametrization with a deficit at least the degree. This uses the split dimension calculation of Lemma 4.13.1.

## Combining the estimates

`CoveredBy` tests geometric vectors satisfying the imposed jets outside the chosen open. Each such vector must give an exceptional point or admit multiple contact as in `MovingJet.HasContact`. `HasLeviCharts` takes the exceptional condition to be `LeviImage.Parametrized` with a specified deficit. `CoveredBy.split` supplies it from the split criterion above. The general condition also allows parametrizations over varying algebraic extensions.

In `HasLeviCharts.contact` take the set of all points admitting these parametrizations. The pointwise codimension lemma bounds its codimension from below by the deficit. If this exceeds the number of imposed coefficients, the set qualifies as the exceptional set in `HasContactCharts`. Outside it the covering condition gives the required contact. For jet lengths at least two, `CameralChartData.leviThreshold` then combines the moving contact estimate and `incidenceThreshold` to obtain a section meeting the open for sufficiently positive twists. It requires the number of coefficients to be strictly less than the degree and the covering condition with that degree as deficit. It leaves the construction of the charts and the geometric covering as hypotheses.
