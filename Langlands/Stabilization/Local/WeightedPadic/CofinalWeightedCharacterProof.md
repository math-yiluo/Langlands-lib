# From fixed spaces to the rational weighted character

`cofinalWeightedCharacter` proves `CofinalWeightedCharacterStatement` for a chamber system with comparable regular blocks at arbitrarily small levels. The corollary `rationalWeightedCharacter_of_blockRegularity` deduces `RationalWeightedCharacterStatement` assuming `BlockRegularityStatement`. Indeed, van Dantzig's theorem provides an open subgroup inside the intersection of a prescribed identity neighborhood with the common compact open subgroup. Existence and comparison at this level give `HasCofinalWeights`.

## A common set of regular parameters

Choose a countable neighborhood basis at the identity. Apply `HasCofinalWeights` inside each member. The resulting levels cover every finite-dimensional subspace of the compact model. Indeed, transport a finite generating set through the inverse of the realization at parameter zero. Smoothness supplies an open stabilizer for each transported generator, and some level lies in their intersection. The action formula then puts the original generators in the corresponding fixed space.

Take the intersection of the regular parameter sets at the chosen levels. It is dense by the Baire theorem on the compact Hausdorff torus. It is stable under the designated ambient twists. Every pair of vectors lies in a common block by applying the covering argument to its span. Compatibility on intersections therefore identifies the condition of realizing the weights on this countable family with that of realizing them on every allowed block. To test an arbitrary block vector, compare its image to a representative in the countable family.

## Weight and trace

Twisted induction supplies a unique realization and action. Its compact polynomial property gives the integrated finite-level input for the weighted trace theorem. Apply that theorem on the common family and transport existence and uniqueness of the weight to all blocks. For the limit on an arbitrary individual block, apply `WeightedReal.regularWeight` directly to its regular chamber data at the given parameter. This argument uses only regularity on that block.

In the ordinary specialization the chart conventions identify the origins. The action on the unipotent subgroup at the identity is trivial, so the modulus formula and uniqueness of Haar scaling give square root one by positivity. The height at one vanishes. The section action formula then gives the identity origin operator under the untwisted hypotheses, and the trace theorem yields the ordinary trace formula.

Choose these realizations, actions and weights for each tempered datum. Their respective uniqueness statements give uniqueness of the resulting trace family.

## Equivariance and Fourier coefficients

The common inclusions and origins identify the height projection and based ambient chart for the chosen parabolic with those for the Levi. The relative height relation puts a pulled-back ambient twist among the twists preserving the regular parameters and block weights. Together with the action and origin twist formulas this gives the ambient equivariance of the trace.

The integrated polynomial result gives torus smoothness, rapid decrease, summability and Fourier reconstruction. The trace result gives continuity and integrability. Reindex the rational coefficient by the lattice isomorphism and commute the phase with the trace value in the integral to obtain the torus coefficient.

For the multiplier formula, choose an ambient lattice using `Weighted.heightLatticeLaws`. Extend the lattice projection to a real linear map by prescribing its values on a basis for the full Levi lattice. The same basis over the integers generates the lattice, so the extension agrees with the projection there. Precomposition takes ambient periods to Levi periods. It therefore descends to a map of tori, and the representative formula for the phase gives `DualProjection`.

Apply `heightSupport` to the based ambient chart. If the image of the Levi origin has ambient coordinate $z$, the based chart subtracts $z$. Use the multiplier $t \mapsto b(g^{-1}(t+z))$, where $g$ gives the ambient coordinates. The translations cancel pointwise on the test function. At the projected lattice vector the added $z$ restores the affine Levi height. This calculation uses the chosen ambient lattice in universe zero, while the equivariance assertion allows an arbitrary ambient universe.
