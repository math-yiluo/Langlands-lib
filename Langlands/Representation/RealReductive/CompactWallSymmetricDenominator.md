# Symmetric normalization of the compact denominator

Let $x$ be a logarithm of the base point in the compact Cartan and $S$ the positive roots of the chosen chamber. `CompactCartanSliceBasis.symmetric_denominator` identifies the slice denominator at $y$, multiplied by $\exp(\rho(S)(x))$, with

$$
\prod_{\beta\in S}\left(\exp(\beta(x+y)/2)-\exp(-\beta(x+y)/2)\right).
$$

The proof uses the exponential action on the opposite root spaces and `prod_negativeFactors_eq` to obtain the product of $1-\exp(-\beta(x+y))$. Combining the two half-sum exponentials and distributing over this product gives `schmidSymmetricDenominator`. No division by a root factor occurs, so the identity holds on the walls as well.

`symmetricWallDerivative` takes the normal derivative of this symmetric product at the compact wall point, in the coordinates `compactWallChart`. The identity `compactWallDerivative_eq_symmetric` follows by differentiating the slice formula with the same constant factor. In `symmetricWallDerivative_flip`, changing one positive root to its negative reverses the sign of the entire derivative by `schmidSymmetricDenominator_flip`.
