# Normalized swap of character segment quotients

`CharacterSegmentBoundaryPresentationStatement` gives normalized regularity at unseparated endpoints for two centered rank-one segments over ℝ or ℂ whose quotient blocks have determinant-character covariance.

This is the regularity step of the character calculation in Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §I.7. The Lean proof identifies the segment block shape with the two-block parabolic by equality of the total ranks and the two block sizes. The boundary presentation transports along those equalities. Existence of an initial unnormalized presentation and admissibility of the permuted blocks follow from irreducible admissibility of the segment quotients. The resulting low boundary denominator meets the hypothesis of `discreteSeriesCharacterSegmentSwap`, which applies the cancellation between the normalizing numerator and the boundary product.
