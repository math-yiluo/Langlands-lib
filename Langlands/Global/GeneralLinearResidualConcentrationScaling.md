# Scaling the mass on a vertical plane

For an interval chart with $k$ intervals let $E$ be the Euclidean space of
imaginary translations. Its dimension is $k-1$ by the linear equivalence
`intervalCentreEuclideanEquiv` and `finrank_intervalCentreSpace`. Write
$z_T(v)$ for the plane parameter at centre $x(T)$ and $v\in E$.
`HasScaledPlaneGrowth` means that one constant $A\ge0$ gives
$$
 |H(T,v)|\le A T^q (1+\|z_T(v)\|)^N\qquad(T\ge1).
$$
Here $q,N$ are natural numbers, and the real centres can vary arbitrarily.

Suppose the imaginary part of $s$ comes from a centre $y$, corresponding
to $v_0\in E$. Then `tendsto_concentrationMass` gives vanishing of the
mass with power $k+N$ if $q<k-1$. To see this, for each interval take its
first slot. The imaginary difference in that slot recovers the corresponding
coordinate of the centre displacement. The operator norm of the Euclidean
equivalence therefore gives
$$
 1+\|T(v-v_0)\|\le C(1+\|T(z_T(v)-s)\|).
$$
The triangle inequality gives $1+\|z_T(v)\|\le(1+\|s\|)(1+\|T(z_T(v)-s)\|)$.
After spending $N$ powers on the polynomial growth, the mass is bounded by
a constant times
$$
 T^q \int_E (1+\|T(v-v_0)\|)^{-k}\,dv
 = T^{q-(k-1)} \int_E (1+\|w\|)^{-k}\,dw.
$$
The equality uses translation invariance and `Measure.integral_comp_smul_of_nonneg`.
The last integral is finite by `integrable_one_add_norm`, giving the limit by
comparison. The proof uses a nonnegative integral inequality and does not
require a separate integrability hypothesis on $H$ for this estimate.
