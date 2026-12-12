# The source intersection for a permuted cut

For source shape $B$, maximal target cut $i$ and minimal representative $w$, the source intersection Levi splits each block according to whether $w(a)$ lies among the first $i+1$ coordinates. `HasDiscOnSourceCuts` asks for the closed disc bound on the corresponding source Jacquet module for every central lift of the diagonal taking value $\varpi^n$ on those coordinates and $1$ elsewhere.

`sourceCuts_of_tensor` deduces this condition from irreducibility, unitary central characters and maximal Jacquet bounds on the factors of a metaplectic tensor product. Minimality makes the indicated subset an initial segment within each source block. Apply `exists_inner_ray` separately to obtain the inner shapes and lifts. To identify the flattened refinement with the shape of the vanishing roots, `cut_refinement_shape` uses `kpBlock_vanishingRoots_iff`. Equality of the corresponding block relations implies equality of the block Weyl subgroups and hence equality of shapes.

The isomorphism `refinedCoveredFineJacquetKPLeviIso` transports the root-indexed Jacquet action to the refined shape. The Levi equivalence preserves the underlying lift and takes central elements to central elements. The diagonal block embedding reassembles the projections of the inner lifts, so `unitDisc_refinedCoveredFineJacquet` applies.
