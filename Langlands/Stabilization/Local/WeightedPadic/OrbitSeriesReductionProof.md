# Fourier expansion of the virtual inducing orbit

`orbitSeries_of_rationalDescent` proves `OrbitSeriesReductionStatement`.
It derives `OrbitSeriesStatement` from `RationalDescentStatement` and
`RationalWeightedCharacterStatement`, using the notation of `OrbitSeries`.

## From induced traces to the face sum

Fix a parameter $\nu$ and face data $H$. For each summand of the orbit,
rational descent supplies a tempered representation $\pi_i(\nu)$ whose
trace equals the trace of the specified induced action. By
`TraceOrbitReduction.traceAt_zero` the trace vector at zero represents
that same trace, since the phase is then constant $1$. The formula for
the orbit now holds inside the trace span. Applying the linear map $w$,
using its prescribed values on trace vectors, and applying descent to
each $\pi_i(\nu)$ gives
$$
 w(u(\nu))(f)=\sum_Z d_Z K_Z(\nu),\qquad
 K_Z(\nu)=\chi_{y_0}(\nu)\sum_i c_i H.value(\tau_i,Z,\nu).
$$
Here $y_0$ is the common orbit shift. Interchanging the two finite sums
collects all summands with the same face.

## Smoothness and Fourier coefficients

To apply the weighted character laws to the inner Levi of each face,
one needs admissibility of the character on $\tilde Y_Z$. Unitarity is
part of the face data. A fixed central rational point of $Y_Z$ lies in
the Levi $N$ because the Levi is the centralizer of a cocharacter and
`rationalCenterComparison` identifies the rational center. The lift is
central by injectivity. Equivariance of the twisted embedding at the
identity, followed by cancellation of its origin, shows that the lift
is fixed. Compatibility of the characters and admissibility on $\tilde N$
give the required triviality.

The character laws give smoothness of each summand. In each finite
linear chart the common phase is the exponential of a linear function,
so $K_Z$ is smooth. `Schwartz.fourierSeries` gives rapid decrease of
$a_Z=\operatorname{torusCoefficient}_\sigma(K_Z)$ and pointwise inversion.
Applying Fourier synthesis at zero and taking norms gives
$\sum_y |a_Z(y)|<\infty$. Substitution into the finite face sum yields
the asserted series for every probability Haar measure $\sigma$.

## The finite window and the two projections

Write $p_Z$ for `OrbitSource.other`, $z_Z$ for the height of the origin
of the inner Levi embedding and $S_Z$ for the heights on the topological
support of the face test. The set $S_Z$ is finite by compactness and
local constancy. In the integral defining $a_Z(y)$ the phases multiply
to $\chi_{-(y-y_0)}$. Integrability from the character laws lets us
integrate the finite sum term by term. Each resulting weighted
coefficient has index $x=U.d^{-1}(y-y_0)$ and affine height
$t=p_Z(y-y_0)+z_Z$.

If $t\notin S_Z$, the point cutoff at $t$ kills the common face test.
The cutoff law also preserves the coefficient at $x$, so all these
coefficients vanish. Thus
$$
 p_Z(\operatorname{supp}a_Z)\subseteq
 \{t-z_Z+p_Z(y_0)\mid t\in S_Z\}.
$$
This inclusion holds even for a zero determinant.

For $d_Z\ne 0$, a difference in the joint kernel of $q$ and $p_Z$
realizes in $\mathfrak a\cap\mathfrak b^\perp$ by the orthogonal
projection formula for $q$. The relative space description of the inner
Levi places it also in $\mathfrak a\cap Z^\perp$, since $Z$ lies in
the central space of the face root system. These two subspaces have
zero intersection by `measureFactor_ne_zero_iff`. Injectivity of the
realization proves joint injectivity.

Finally rational descent supplies face data and `spectralMeasure`
supplies a probability Haar measure. Reindexing the faces by a finite
ordinal and using the actual projected supports as the finite windows
gives the required `InducedOrbit.DescentSeries`.
