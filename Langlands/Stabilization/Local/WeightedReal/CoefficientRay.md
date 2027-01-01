# Derivatives of normalized operators from coefficient bounds

`CoefficientRayStatement` concerns a family of unitary isomorphisms
$N:X\to\operatorname{Isom}(H,K)$ between complex inner product spaces. On
the line $x+t\xi$ in a real normed space $X$, suppose its action on each
vector is smooth. Write the inner product linearly in the second argument.
For each $v\in H$ and $w\in K$ suppose that on a punctured neighborhood
of zero

$$
 \langle w,N(x+t\xi)v\rangle=
 \int_Y a(t)\langle P_w(m),U_v(m,t)\rangle\,d\mu(m).
$$

Here $P$ and $U$ take values in a common complex inner product space.
The scalar $a$ and the functions $U_v(m,\cdot)$ are smooth on the real line.
The functions $P_w$ and the derivatives of $U_v$ through order $d$ at each
$t$ are almost everywhere strongly measurable in $m$.

On an open neighborhood of zero assume for $0\le j\le d$ that
$|a^{(j)}|\le A$, $\|P_w(m)\|\le p(m)\|w\|$, and
$\|\partial_t^j U_v(m,t)\|\le q(m)\|v\|$, with nonnegative $A,p,q$
and $pq$ integrable. Then `HasRayDerivativeBound` holds with constant
$2^d A\int_Y pq\,d\mu$. Indeed, Leibniz's formula and Cauchy–Schwarz give
an integrable majorant for all differentiated pairings. This also makes
the integral continuous at the omitted point.

## Origin and scope

In J. Arthur, *Harmonic Analysis of the Schwartz Space of a Reductive Lie
Group II*, Lemma 4.1 (p. 4.4), (4.4) (p. 4.9) and Lemma 4.5 (p. 4.10),
the input coefficient has a bound with spatial factor
$\Xi(m)e^{\varepsilon\sigma(m)}$ after pole cancellation, and the test
coefficient has decay $\Xi(m)e^{-b\sigma(m)}$ with $b>\varepsilon$.
These give the two majorants up to the polynomial factors in the spectral
and compact parameters.

For the use in J. Arthur, *On the Fourier transforms of weighted orbital
integrals*, pp. 172–174, (r.8) and Lemma 2.1, take $a$ to include the
regularized inverse normalizing factor. Testing a Hilbert–Schmidt pairing
on rank-one operators with a common unit covector gives a vector pairing
of the displayed form. This is the analytic implication from that identity
and pointwise estimates to the directional estimate used by
`DerivativeWeightStatement`. The construction of the coefficient maps,
their pointwise estimates and the spatial integrability are hypotheses.
