# Affine neighborhoods of fixed relative dimension

`exists_affineOpen_smoothOfRelativeDimension X x` proves that every point
\(x\) of a complex scheme \(X\) smooth over \(\mathbf C\) has an affine open
neighborhood \(V\) such that \(V\), with the induced structure map, is
smooth of some relative dimension \(n\) over \(\mathbf C\). A smooth morphism
is locally standard smooth, and a standard smooth algebra has a submersive
presentation whose dimension is the relative dimension.

`locallyConnectedSpace_complexPoints_of_smooth X` proves that the complex
points of a smooth complex scheme, with the classical topology, form a
locally connected space. On such an affine open of relative dimension
\(n\), the complex points carry the published complex manifold atlas
modelled on \(\mathbf C^n\) (`smoothAffineChartedSpace`), with the same
topology by `schemePointTopology_eq_affine`. Charted spaces over locally
connected models are locally connected. The complex points of the affine
opens form an open cover by open embeddings
(`isOpenEmbedding_schemePointMap`).
