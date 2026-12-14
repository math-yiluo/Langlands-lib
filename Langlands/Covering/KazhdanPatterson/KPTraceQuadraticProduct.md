# Quadratic signs and grouping by places

The extra factor in the even-degree star map uses the quadratic Hilbert symbol with values in $\{1,-1\}$. To apply reciprocity to the factors coming from an extension field, one needs to multiply those signs over all places above each base place.

For a number field $K$ and $a,b\in K^\times$, `kpTraceQuadraticSign` is `placeSteinbergSymbol` of order two evaluated at the images of $a,b$, transported back to $\mathbb Z^\times$. The transport inverts `kpSignRootOfUnity` using the dichotomy $z^2=1\Rightarrow z=1$ or $z=-1$. At a finite place `kpTraceQuadraticSign_inl` identifies the result with `LocalClassField.hilbertSymbol` by the comparison `hilbertNormResidue_quadratic` in the completion.

`kpTraceQuadraticSign_product` transports `finprod_placeSteinbergSymbol` along the multiplicative equivalence. The two arguments are units at almost all places, where the symbol on local units is trivial outside a finite set. This proves `kpTraceQuadraticSign_finite`. For any map from the places to an index set, `kpTraceQuadraticSign_group` bounds the support of the grouped products by the image of this finite support and applies `Finset.prod_fiberwise_of_maps_to` to recover product one.
