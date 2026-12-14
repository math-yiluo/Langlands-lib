# Cartan weights for localized Weyl integrals

Let $e$ denote the exponential of a Cartan algebra with values in the Cartan subgroup, in the full group setting. Every neighborhood of zero maps to a neighborhood of one. Indeed, the local ambient exponential chart identifies sufficiently small logarithms of Cartan subgroup elements with vectors in the Cartan algebra, by the description of its Lie algebra in `CartanWeylSubgroup`.

Write $D$ for the Weyl discriminant. `cartanWeylTerm` is the orbital integral multiplied by $|D|$. A class function multiplying the test function passes through this integral as a scalar evaluated at the Cartan element. The identity also holds for the total Bochner integral when the orbital function is nonintegrable, and both sides vanish in the noncentralizing branch of the definition.

Suppose $U$ is an injectivity domain for $e$ with a Haar change of variables to additive Haar measure on $U$. Let $b$ be a chart bump supported in $U$ and in the domain of the segment logarithm coordinates on the Lie algebra. The invariant ambient cutoff $\chi$ is chosen so that every Cartan element in its closed support has a preimage in $U$ where $b=1$. For an adjoint-invariant weight $W$ and scalar $c$ the Cartan weight is
$$w(X)=c\,b(X)\chi(\exp X)W(X).$$
It is smooth for smooth input factors and its closed support is contained in the closed support of $b$.

Apply the class function identity to the segment multiplier for `phaseFactor`. The resulting Weyl term vanishes off $e(U)$. After pullback to $U$, injectivity ensures the bump equals one wherever the multiplier is nonzero. The phase there is precisely the restricted negative trace form. Hence the quadratic integral with amplitude $w$ times `weylOrbitalExp` equals $c$ times the subgroup integral of the localized Weyl term. Assuming integrability of the latter terms at every real parameter, the parameter zero case also gives integrability of the amplitude, since the total division convention in Lean makes the exponential factor one there.
