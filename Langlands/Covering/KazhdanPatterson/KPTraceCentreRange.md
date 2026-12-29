# From local central power images to the quotient centre measure

Work over a totally complex number field with the cover data in rank $r+1$. Write $q=n/\mathrm{kpCenterDegree}(r+1,n,c)$. Let $X$ be the centre of the linear determinant norm one group, $Y$ the centre of the cover modulo the lifted positive scalars, and $\pi:Y\to X$ the quotient centre projection.

The theorem `quotientCentreMeasure` proves `QuotientCentreMeasureStatement` in this setting. Suppose the two families of local central Haar measures satisfy `ProjectedMeasures`. For any Haar measure $\nu$ on $X$ there is a Haar measure $\rho$ on $Y$ such that
$$
\pi_*\rho=q^{-1}(x\mapsto x^q)_*\nu.
$$
This is the normalization used in `projectedSplitCentres`.

## Proof

At each place, projection on the covering centre and the power map on the linear centre are proper. This follows from properness of the ambient projection, closedness of the centre and `kpTrace_local_centre_pow_proper`. The prescribed equality of pushforwards gives equality of the two images by `kpTrace_range_of_map`. Since the projection kernel is central, a local covering element is central exactly when it projects to a $q$th power in the linear centre.

Lift an adelic covering element to the restricted product of local covers. Centrality is detected coordinate by coordinate by `coverMap_mem_center_iff`. For a central element choose a central root of each projected coordinate. The local level condition in `ProjectedMeasures` puts these roots in the linear levels at almost all places, so they give an adelic element. Conversely, a central adelic root provides local roots at every place, and the local criterion gives centrality in the cover.

To pass to the quotient centres, give an element of either centre split coordinate one. On the linear side, lift its power to the full cover by surjectivity. The criterion just proved makes the lift central. On the covering side the same criterion supplies a linear root. Taking the second split coordinate in each case proves $\pi(Y)=X^q$.

Finally `proper_quotientCentreProjection` and `proper_normOneCentre_pow` allow `kpTraceHaarImages` to give equal pushforwards. Rescale the resulting covering measure by $q^{-1}$, the factor needed to restore the positive real coordinate.
