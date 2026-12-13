# Products of integral block groups

For a finite family of `IntegralBlockOrbit` data over a normal domain $A$, `IntegralBlockProduct` forms the products of the ambient, triangular and diagonal schemes. The homomorphisms `incl`, `embed` and `proj` are the products of the diagonal inclusion, triangular inclusion and diagonal projection respectively.

`exists_split` applies `FiniteEtaleSplitCover.domainCover` to a family indexed by two copies of the original index set, one for the multiplier rings and one for the distinguished coefficient rings. This gives a common finite étale splitting domain. Its spectrum covers the base by integrality and injectivity.

`cover` constructs a `BlockBorelCover` using this extension. The projections exhibit products on test schemes, and the same remains true after base change. Each product map commutes with the projections. `ClosedFactors.product` therefore combines the individual split diagrams, indexing the factors by the multiplier indices and embeddings of each multiplier ring into the chosen domain. Finite ordinals provide small index types for these diagrams.

For a nonempty family, `induced_center` proves that every field fibre of the ambient product has an induced scheme-theoretic centre. The block cover gives smoothness and affineness on this fibre. The individual centre representations follow from the common splitting, and the restricted diagonal groups of block scalars have induced field fibres. The result follows from `IsPointProduct.induced_center_baseChange`.
