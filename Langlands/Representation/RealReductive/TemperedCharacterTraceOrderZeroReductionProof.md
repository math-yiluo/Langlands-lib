# From the character estimate to the order-zero trace

`Langlands.RealReductive.temperedCharacterTraceOrderZeroReduction` proves
`TemperedCharacterTraceOrderZeroReductionStatement`. It assumes the weighted
integrability in `TemperedCharacterWeightIntegrableStatement` on the same
group and in the same representation universe. The proof adapts the passage
to integrals and finite compressions in Harish-Chandra, *Discrete series for
semisimple Lie groups II* (1966), Theorem 9, its corollary and Theorem 10,
pp. 51–53, to continuous tests on the zero group $H={}^{0}G$.

The scalar action implies continuity of the split character. Smooth compactly
supported functions on $H$ are tests for the reductive structure on $H$ with
trivial split character. They extend to tests on $G$ for the given character,
with the original restriction to $H$. Applying the character hypothesis to
extensions of smooth bumps gives local integrability of $\Theta$.

For $r\ge 0$, the order-zero seminorm gives
$|f|\le C_r\Xi(1+\sigma)^{-r}$. At the exponent supplied by the premise this
gives integrability of $f\Theta$. Irreducibility, unitarity on $H$ and scalar
action of the split component give admissibility. By `temperedLpXi`, each
$K$-finite diagonal coefficient $c$ satisfies $|c|\le B\Xi$. Thus $|fc|$ is
bounded by $C_r B\Xi^2(1+\sigma)^{-r}$, integrable by
`xiSquareWeightIntegrable` for $r$ at least the maximum of zero and its threshold.

`OrderZero.translate_space` gives the finite-dimensional source $E$ of left
translates of $f$. `OrderZero.common_trace` supplies one orthonormal basis
$(v_i)$ of a finite-dimensional $K$-stable space for all equivariant compactly
supported families on $E$. Put
$$
 c_i(g)=\langle v_i,\pi(g)v_i\rangle,\qquad D=\Theta-\sum_i c_i.
$$
The coefficients are continuous, hence $D$ is locally integrable. For each
member of a smooth compactly supported equivariant family, the extended test
gives an operator with trace equal to the character integral. Its vectorwise
integral on $H$ is exactly the one in `OrderZero.common_trace`, so the trace
also equals the sum of the coefficient integrals. Subtraction gives vanishing
of the pairing with $D$.

`OrderZero.continuous_pairing_zero` passes this identity to continuous
compactly supported families by right convolution. `OrderZero.pairing_zero`
then applies left invariant cutoffs to $E$ and uses integrability of $fD$ to
obtain $\int_H fD=0$. Expanding the finite sum under the integral gives the
required equality with the same vectors, each of which is $K$-finite.
