# Whittaker values detected by compact averages

Let $B$ be a compact subgroup of the adelic cover with finite Haar measure
$m$ as in `borelWhittakerCoefficient_eq_zero_of_finiteWeights`. Fix a
continuous compatible lift of the upper unipotent group agreeing with the
rational lift on rational points, and a continuous adelic character trivial
on the field. For a continuous rationally invariant function $\phi$, consider
its right averages
$$
A_a\phi(g)=\int_B a(b)\phi(gb)\,dm(b).
$$
Assume for each continuous weight of finite left translation span that the
average is continuous and rationally invariant and its Whittaker coefficient
vanishes at $g$. Then the Whittaker coefficient of $\phi$ vanishes at $g$.

The proof uses the domain integral from `BorelWhittakerSpan`. Integrate the
Whittaker integrand at $gb$ over the unipotent fundamental domain with values
in $C(B,\mathbb C)$. The domain has measure one and lies in a compact set.
The continuous integrand therefore has bounded norm and separable essential
range. Applying `CompactHeightAverage.weightCLM` to the Bochner integral gives
the Whittaker coefficient of $A_a\phi$ at $g$. By
`CompactHeightAverage.eq_of_finiteWeights` these pairings detect the entire
continuous function on $B$. Evaluate it at the identity.

`compactAverageMap` averages the values of a linear map $T$ into continuous
functions, preserving linearity. In
`borelWhittakerCoefficient_proportional_of_finiteWeights`, assume the values
of $T$ and of its finite-weight averages are continuous and rationally
invariant. If the Whittaker functionals at $g$ of all these averages are
multiples of one form $L$, apply the vanishing result to $T y$ for
$y\in\ker L$. This proves proportionality for $T$ itself by subtracting a
multiple of a vector with $L$-value one, with a separate argument for $L=0$.
This is the compact averaging step for passing from compact-finite to smooth
sections in semilocal Whittaker factorization.
