# Lifting the Lie group atlas and descending germs

`infiniteCoverPlot` proves `InfiniteCoverPlotStatement`.

For a local homeomorphism to a finite-dimensional Hausdorff real manifold, lift its charts to the source. Choose a local inverse at the image of the identity. The inverse is smooth on its open domain by `contMDiffAt_liftedChartedSpace_iff`, since composing it with the projection gives the identity there. Composing with the given smooth function then gives a smooth function on this open set. The smooth cutoff lemma `exists_contMDiff_eventuallyEq` from `CentralCoverUniformGrowthClosed` extends its germ to a globally smooth function. Pulling back to the original chart recovers the given function near the identity.

For a homomorphism to a Lie group the lifted charts give a Lie group by `lieGroup_liftedChartedSpace`. Apply this construction to the specified smooth atlas of the infinite adelic points. By `isPlotSmooth_iff_contMDiff`, the smooth extension belongs to the space of plot-smooth functions.
