# From the selected covering tests to a global convolution

`kpLabelConvolution` proves `KPLabelConvolutionStatement` in four steps. All integrals use the measures in the statement, including the unnormalized covering Haar measure in `kpTraceCoverIntegral`.

## The finite test

`finiteCovariance` transports anti-genuineness through the local covering equivalence on the selected set. The tail units satisfy the same law. Thus `kpJointTensorPullback.cover` applies without a matching hypothesis. It identifies the pullback of the finite tensor along `jointCoverMap` with the product of the selected factors and gives vanishing off the range. This product map has open range and is proper. `compactPullback` uses the quotient map onto the range to prove continuity there. The range is also closed, so extension by zero is continuous. The image of the compact tail times the product of the closed supports contains the support.

## Descent through the shared coefficients

For two decompositions $gy=g'y'$ with $g,g'$ pure archimedean and $y,y'$ pure finite, the linear projections of $g,g'$ coincide by the adelic splitting. Hence $g=zg'$ for a coefficient $z$ and $y'=zy$ by centrality. Both test factors transform by the same inverse character. This gives $b(g)f(y)=b(g')f(y')$ where $f$ is the finite tensor. `descendLabel` uses this equality and surjectivity of the product map to define $k$. The equality $k(gy)=b(g)f(y)$ gives anti-genuineness, and `ProductAssembly.Factors.test` proves continuity and compact support.

## The two projections

`tail_mem` and `tail_range` compare the outside subgroup before discarding the infinite coordinates with the product of the unselected finite levels. After applying `traceFiniteMap` they give exactly the same translations. Consequently the projections onto fixed vectors agree. `linear_projection` intertwines the outside projection and integrated tests with the inclusion of the label. Extension by zero contributes the rightmost label projection. Since the archimedean operator commutes with all finite translations, it commutes with the compact tail projection as well.

## Normalization

`finite_integral` applies `kpJointOpenProduct.test_product` to the finite test product after the tail projection. Haar probability on the tail supplies precisely that projection. This gives the factor `jointCoverMass`. `full_integral` applies `ProductAssembly.product_integral` to the finite and archimedean integrations, producing the factor `ProductAssembly.scale`. Both numbers are positive by their Haar comparison formulas. Multiplying them gives the scalar of the required equality on every input vector.
