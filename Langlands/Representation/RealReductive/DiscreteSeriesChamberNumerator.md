# The discrete series numerator based at a compact Cartan point

This rewrites `IsDiscreteSeriesCharacterFormula` in the normalization of `cartanSliceDenominator`. The hypotheses include a compact Cartan, a basis for a chamber with positive roots determined by the parameter $\lambda$, and $^0G=G$. The base point $b=\exp x$ can lie on a wall. Only $b\exp y$ has to be regular.

For a compact Weyl element $w$, `discreteSeriesWeylRate` is $w\lambda$ and `discreteSeriesWeylDet` is the determinant on the real Cartan, both computed with the chosen quotient representative. The coefficient `discreteSeriesChamberCoefficient` is

$$
(-1)^q \det(w)\exp((w\lambda-\rho)(x)),
\qquad q=(\dim\mathfrak p-\dim\mathfrak a_G)/2.
$$

`discreteSeries_slice_numerator` proves that the slice denominator times the character is the sum of these coefficients times $\exp((w\lambda)(y))$ over the compact Weyl group.

The proof first evaluates the diagonal entries of the group adjoint in the labelled weight basis. The half-sum identity from `CartanWeightTransport` then gives the denominator as $\exp(\rho(y))$ times the negative-root product at $b\exp y$. The product comparison in `CompactCartanSliceRoots` allows direct substitution of the character formula. Multiplicativity and the specified differentials evaluate the two character factors at $\exp x$ and $\exp y$. The factor $\exp(\rho(y))$ cancels the shift at $y$. This argument works for any logarithm supplied for $b$ and uses no division by a root factor at $b$.
