# Tensor projection of the germ of a Cartan numerator

`projectedCartanCoefficient` assigns a coefficient to a numerator index
$j$ and tensor weight basis index $i$ at $g$. If $\Lambda_j+\mu_i$ belongs
to the Weyl orbit of the target parameter, it is the product of the original
coefficient $\kappa_j$ and the $i$th diagonal entry of $F(g)$ in the weight
basis. Otherwise it is zero. Here $\mu_i$ is the complexification of the real
slice weight in chart coordinates.

`cartanSliceNumerator_of_isLocalTensorCharacterDerivative` derives this
rule from `mul_cartanSliceDenominator_of_isLocalTensorCharacterDerivative`
and `cartanSliceHighestWeightCharacter_shift_eq_iff`. It assumes the
central element acts by one at the target and zero at each distinct shifted
character. It requires the local tensor derivative identity, local conjugation
invariance of the seed, and a numerator expansion with the chamber half sum.

The proof moves the base point to $gS(x)$ for small $x$. Regularity and local
invariance persist there. Recenter the numerator and divide by the denominator
to apply the pointwise radial formula. Its highest weight is
$\Lambda_j-\rho+\mu_i$, giving exactly the indicated orbit test. The factor
$e^{-\rho(x)}$ from recentering cancels against the normalization. The
$i$th diagonal entry at $gS(x)$ contributes $e^{\mu_i(x)}$, which combines
with $e^{\Lambda_j(x)}$ to give the new numerator exponent. This proves a
germ identity, so repeated projections can use the resulting numerator even
when some exponents coincide.
