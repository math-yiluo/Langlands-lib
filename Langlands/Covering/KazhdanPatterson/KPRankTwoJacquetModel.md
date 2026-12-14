# Recognition of a genuine Jacquet module by central traces

`IsRankTwoJacquetModel` specifies an equivalence of the normalized Jacquet module along the diagonal Levi with the torus representation of a given inducing datum.

For an irreducible genuine representation, `isRankTwoJacquetModel_of_values` deduces this equivalence from `HasRankTwoTorusValues` under the untwisted diagonal pairing, skew symmetry and radical assumptions. Evaluating at one gives equality of dimensions with the inducing representation. Hence the Jacquet module is nonzero and has an irreducible genuine quotient. By `exists_kpTorusModel` the quotient is another torus representation. Both torus representations have dimension equal to the power index by `rankTwo_torus_finrank`, making the quotient map bijective.

The central action of the quotient therefore determines the central action on the Jacquet module. The equality of traces gives equal central characters on the distinguished lifts of diagonal powers by cancellation of the common positive dimension. The characters also agree on coefficients by genuineness. These elements generate the centre by `rankTwoTorusCentralLift_surjective`. Stone–von Neumann uniqueness identifies the two inducing models. First adjunction then gives `IsRankTwoJacquetModel.embedding`.

`rankTwoSpecialTransfer_of_metaplectic` assumes the discrete metaplectic correspondence. Apply it to the ordinary special constituent with the product scalar character and the ambient central character of the inducing datum. `rankTwo_jacquet_values` gives the required traces for its preimage. The embedding above identifies the preimage with the genuine irreducible socle, and transport of the lift gives the special transfer.

`rankTwoPrincipalSeries_of_metaplectic` combines this result with the exceptional and principal series reductions. It assumes the discrete correspondence, good regular support, the covered induced character formula and local integrability of covered characters. These implications are internal applications of the stated Jacquet, torus and transfer results.
