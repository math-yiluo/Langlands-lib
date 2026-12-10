# Adjunction unit for the étale coefficient universe lift

`inverseImageLiftUpperStarIso_unit` identifies the image of the small-universe inverse-image adjunction unit under the coefficient lift with the lifted unit followed by the inverse pullback comparison. Equivalently, composing the lifted small-universe unit with the forward comparison gives the unit of the lifted inverse image.

The proof restricts to the affine étale site. There the counit of the dense-site equivalence cancels with its unit by the triangle identity and naturality. The affine adjunction unit is the Kan-extension unit followed by the sheafification unit. The two isomorphisms in `inverseImageLiftIso` carry these units to the corresponding units with lifted coefficients. The unit formula for uniqueness of left adjoints passes from the affine construction to the package's étale pullback.

`liftComparisonSquare` is the inverse of `inverseImageLiftUpperStarIso` as a square of functors. `mate_liftComparisonSquare` uses the unit calculation to show that its mate is the identity on the common direct-image and coefficient-lift functor. The two orders give the same functor by precomposition on the site and postcomposition on coefficients.
