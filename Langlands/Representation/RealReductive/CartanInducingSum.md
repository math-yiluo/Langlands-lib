# Pointwise induction on an arbitrary θ-stable Cartan

Fix a finite family $k_j$ as in `IsCartanLeviFamily`, a regular character function $\Theta_\delta$ for the inducing representation on the zero Levi, and a parameter $\nu$. `cartanInducingSum` at $y$ in the Cartan subgroup is

$$
\sum_j \operatorname{inducingCharacterTerm}(\Theta_\delta,\nu,k_j y k_j^{-1}).
$$

For basic data with `IsConnectedRealPoints` and full zero group, `inducedCartanCharacter_eq_sum` identifies this function at every regular point with $|D_G(y)|^{1/2}\Theta(y)$. Here $\Theta$ is a regular character function of the normalized induction and the split component acts on this induction through the inverse of the specified split character. The Cartan need not be contained in the Levi. The sum is zero for the empty family and retains every index at exceptional regular points.

This derives a pointwise form of the induction formula of `InducedCartanCharacterStatement` from `inducedCharacterDistribution` and `inducingCharacterTermInvariance` by the transfer argument of `InducedCartanCharacterReductionProof`. Uniqueness of trace distributions gives almost-everywhere equality with `inducedCharacter` on the zero group. The transfer to a Cartan by `ae_cartanSubgroup_of_ae_eq` uses continuity of the regular character function and conjugation invariance of the distribution's explicit density. At almost every regular point, `IsCartanLeviFamily.representatives` gives an injective enumeration of the Levi class representatives, so the discriminant factor cancels and the sum reindexes exactly.

For the last step, `continuousOn_cartanInducingSum` uses `continuousOn_inducingCharacterTerm` from `CayleyInducedCharacter` and continuity of each fixed conjugation. Both functions are continuous on the open regular set. Haar measure gives positive measure to every nonempty open subset, so the almost-everywhere identity holds everywhere there.
