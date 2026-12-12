# The elementary trace density in matrix coordinates

This module derives the factor in Labesse, Duke Math. J. 61 (1990), Proposition 7, from the matrix description of the roots and the Haar modulus calculation in `SimilitudeRadicalModulus`. Write $\tau$ for the valuation of a torus element $t$ in the given coordinates. For the full group and for a standard Levi the identity is

$$ \operatorname{elementaryTraceDensity}(t)\,\delta(t)^{1/2}=q^{\rho(\tau)}. $$

Here $\delta$ is the modulus of conjugation on the corresponding upper unipotent group. The result holds at every torus element under `HasMatrixRootData`. The Levi argument also assumes that $2$ is invertible.

## Computation

`singletonShape` gives one block per coordinate in every factor. Its parabolic radical is the full upper unipotent group. The square of the modulus on a parabolic radical is a product of absolute values of diagonal ratios over pairs of coordinates in strictly increasing blocks. The square accounts for passing from the similitude group to the matrix factors in the radical filtration calculation.

The diagonal orders of $t$ are those of its uniformizer representative because the difference lies in the compact torus. Thus the product for the full upper unipotent group is a power of $q$, with exponent minus the sum of the positive entry weights evaluated at $\tau$, weighted by the residue degrees.

`sum_degree_weight_eq` partitions the entries according to whether their weight equals a root or half a root. Root injectivity gives uniqueness within each family. An overlap would give roots $\alpha$ and $2\alpha$. The positive degree sum for the latter would force an entry of weight $2\alpha$, excluded by the matrix hypotheses. The two degree sums in the root datum now give $4\rho(\tau)$ for the total. Taking nonnegative square roots gives $\delta=q^{-2\rho(\tau)}$. Multiplication by the inverse modulus from the elementary trace yields the claimed identity.

For the Levi, `standardLevi_sqrt_closedRestrictCharacter` uses `RadicalComplement.halfModulusRatio_apply` to divide out the parabolic radical. The pairs in strictly increasing blocks cancel, leaving precisely the positive pairs in the same block. Applying the same count establishes `standardLevi_elementaryTraceDensity_mul_halfModulus`.
