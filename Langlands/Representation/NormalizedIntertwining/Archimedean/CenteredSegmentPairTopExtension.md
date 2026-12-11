# Restoring the highest entry in a pair of centered segments

Suppose the first segment has length \(a+2\) and a maximal real upper endpoint. Shortening it by its highest entry lowers its center by \(1/2\) and leaves its lower endpoint fixed. Given a surjection from a decreasing fine induction onto the product of the shortened quotients, the theorem gives a surjection from any decreasing fine order of the full pair onto the full product.

The proof adjoins the restored discrete-series coefficient to the shortened surjection by `prependInducedSurjection`. The full fine source agrees with the resulting source by `segmentTopTail_data`. On the quotient side, the three factors carry the shifts
\(x_0+(a+1)/2\), \(x_0-1/2\), and \(x_1\).
They form the flattened induction of a two-block refinement. The first refinement uses the top fusion surjection, and the second uses the map from the one-block induction at zero inner shift to its coefficient. Exactness for `RefinementToBlockSurjectionsFor` gives the map onto the full product. The maximal upper endpoint makes the restored fine order decreasing, and `decreasingDiscreteInductionReorder` transfers the composite surjection to the specified decreasing order. The argument applies over \(\mathbb R\) and \(\mathbb C\).

This is the induction-in-stages formulation of the highest-exponent step in Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.7.
