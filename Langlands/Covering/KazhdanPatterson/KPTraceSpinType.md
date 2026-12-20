# Left spin coefficients and convolution powers

`IsSpinCoefficient H` is the following finite expansion on the spin group,
where $b_S$ denotes `realSpinBasis m S` for even subsets of the coordinate
indices and $\tau$ is the normalized spin trace.

$$H(s)=\sum_S \tau(s b_S)H(b_S^{-1}).$$

For a homomorphism $j$ from the spin group to a group $G$,
`HasLeftSpinType j F` requires this expansion for each function
$s\mapsto F(j(s)g)$. The condition applies to translates of the trace by
`sum_realSpinTrace_basis`. Scalar multiplication and integration of a family
integrable at every spin element preserve it by the finite expansion.

`HasLeftSpinType.convolution` shows that a continuous compactly supported
left factor of this type gives a convolution of the same type with any
continuous right factor. The measure is left invariant and finite on compact
sets. In the convolution evaluated at $j(s)g$, translate the integration
variable by $j(s)$ on the left. Only the first factor now depends on $s$,
so the integration result applies. This gives `HasLeftSpinType.powers` for
all positive compactly supported convolution powers on a locally compact
second countable group.

`IsSpinCoefficient.eq_trace` proves $H(s)=\tau(s)H(1)$ when for each
coordinate vector $e_i$ and $s$ there is a spin element of the same $H$-value
whose unit is $e_i U(s)e_i$, with $U$ the Clifford unit. Indeed, the expansion
makes $H$ scale linearly when the unit is scaled. For nonempty $S$, take
$i\in S$. Conjugating the unit of $b_S^{-1}$ by $e_i$ negates it by the
Clifford reflection coordinate formula. Thus that coefficient vanishes, and
the empty subset contributes the claimed trace term.
