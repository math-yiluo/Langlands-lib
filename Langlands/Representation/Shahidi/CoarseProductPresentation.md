# Unnormalized exchange with an induced block

`HasExchangePresentation` asserts existence of a rational presentation of the unnormalized intertwining integral for the given block family, permutation and scalar Haar measure. This module derives the convergence input needed for coefficient multiplication when an inducing block is itself a product.

`hasExchangePresentation_of_stages` assumes that each block is equivalent to an induction of irreducible admissible representations with fixed real exponents. It uses admissibility of normalized induction, applies `unnormalizedPresentationExistence_proof` to the flattened family and uses `exists_regular_refinedParameter_of_unnormalized` to restrict the resulting family along the affine parameter map. The refinement pullback presents the integral on the original blocks.

`firstPastPairPresentation` uses the singleton and pair refinement at zero outer parameters to treat the exchange of the first factor with the induced product of the other two. The zero-twist equivalences identify the coarse factors with the required inner inductions.

`firstPastPairIntegralComparison_on_right_induced` follows the real slice argument of `CoarseSliceConvergence`. For the exchange with the entire pair it takes the presentation just constructed. The two adjacent exchanges and their flattened compositions still have the ordinary convergence bounds for irreducible factors. On the common right ray the pointwise comparison follows by induction in stages. The three individual factors are irreducible and admissible. Their two-factor product may be reducible.
