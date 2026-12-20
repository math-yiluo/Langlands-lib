# Ordinary truncations preserve arithmetic upper weights

`OrdinaryMixedStatement` concerns bounded constructible complexes on
separated finite type schemes over a finite field, with the coefficient
prime invertible in the field and a fixed complex embedding. Suppose
$K$ has arithmetic weights at most $w$. Let $L$ be a second such complex
for which each ordinary cohomology sheaf $H^i L$ is a subobject or a
quotient of $H^i K$ in the category of sheaves of coefficient modules.
The choice may depend on $i$, and the maps need not come from a map of
complexes. Then $L$ also has weights at most $w$.

Both ordinary truncations $\tau_{\le n} K$ and $\tau_{\ge n} K$ are
bounded constructible and retain this same upper weight bound for every
integer $n$. In particular they preserve mixedness.

The degreewise assertion is the arithmetic consequence of exactness of
geometric fibre realization and the Weil sheaf lemmas
`IsMixedOfWeightsAtMost.of_mono` and `IsMixedOfWeightsAtMost.of_epi` in
`WeilConjectures.DeligneLaumon.Reduction.Weights`. In each degree the
bound on the sheaf is $w+i$. The truncation assertion combines this with
the ordinary cohomology calculation for truncations and the bounded
constructibility result in `OrdinaryBoundsStatement`.
