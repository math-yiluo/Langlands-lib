# Evaluating a centralizing cocharacter

For an elliptic regular element, let a natural family of multiplicative maps from units on affine tests centralize the element. `IsSimilitudeRegular.exists_scalar_of_sq_one` shows that each unit whose square is one maps to the image of a point with square one in the given scalar torus.

The centralizer torus represents the required pointwise subgroup. Its embedding is a monomorphism, so pointwise lifts are unique and hence multiplicative and natural. `AffinePointComparison.map` turns them into a cocharacter. Since the torus is commutative the map is central, and the universal property of the split component factors it through the given scalar torus. Evaluation gives the claim, including the square condition by multiplicativity.
