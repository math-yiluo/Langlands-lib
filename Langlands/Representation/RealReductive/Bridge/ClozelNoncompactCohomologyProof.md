# Transport of relative cohomology and comparison of the degree bounds

`Langlands.RealReductive.Bridge.clozelNoncompactCohomology` proves `ClozelNoncompactCohomologyStatement`. The given pair isomorphisms and their inverses give relative pair maps. The split projection equivalence transports cohomology for the pulled-back tensor action. The tensor product of the two linear equivalences intertwines the compact and Lie actions, as checked on pure tensors. The induced equivalence on values completes the comparison in each degree.

For `n > 1` the basis `harrisUnitaryTangentBasis` gives the tangent quotient dimension `2(n−1)`. For `n = 1` the signature matrix commutes with every matrix and the quotient is zero. In either case the quotient dimension is at most the ambient Lie dimension. A horizontal alternating form of higher degree vanishes on a complement of the compact algebra by the basis criterion. Expanding each argument as the sum of its two projections then shows the form vanishes everywhere. Hence cochains, cocycles and cohomology in these degrees are subsingletons. Extending the shorter Euler sum by these zeros gives equality by the degreewise equivalences.

The comparison identifies the data entering the Euler–Poincaré trace in Clozel (1991), §3.4, printed p. 118, Corollary 3.11. The paired statement records the source.
