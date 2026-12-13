# Split matching in a division chart

Fix a split finite place of the totally real field above a rational finite place, and choose one of the two places of the CM field above it. Let $e$ be the local chart at the chosen place with values in $\Delta^\times$, and let $\theta$ carry the conjugate factor to the chosen one. For a pair of Schwartz–Bruhat functions on $\Delta^\times$, `splitChartProduct` takes the value
$$
\varphi_0(e(x))\,\varphi_1(e(\theta(y)))
$$
on the two split coordinates. `splitChartConvolution` evaluates their convolution at the image under $e$ of the first unitary coordinate.

`isPlaceFactorStableMatching_splitChart` proves stable matching for each regular rational unitary element. It assumes that $\theta$ and $e$ preserve the specified Haar measures. On the division factor the measure comes from product measure, and on the unitary factor it comes from the chosen component by `splitUnitaryFactorEquiv`. The lemma `splitChartConvolution_projection` computes the unitary test on a component of a rational local point by `splitUnitaryProjection`.

## Origin

This is a change of coordinates in `isPlaceFactorStableMatching_split`. Pullback by the two homeomorphisms preserves continuity and compact support. On precomposing the second test with the inverse of $\theta$, the involution cancels. `Hecke.convolutionIntegral_comp_continuousMulEquiv` then transports the convolution using the pushforward identity for the chart measure. The projection formula follows from the definition of the projection.
