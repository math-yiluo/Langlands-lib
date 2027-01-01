# Iwasawa coordinates and the two orbital measure normalizations

`OrbitalIwasawaStatement` is a measure calculation used to compare the
orbital integrals and induction in Arthur, *A stable trace formula I.
General expansions*, §1, pp. 16–22, (1.4), (1.6) and (1.7). It isolates
the change of quotient measures before the change of variables in the
unipotent radical.

Let $M,G$ be locally compact second countable Hausdorff groups with
their Borel structures, $j:M\to G$ a continuous homomorphism, and
$t:X\to G$ a measurable map from a measurable space with an s-finite
measure $\rho$. Write $dm,dg$ for measures finite on compact sets.
Fix $x\in M$. Take `QuotientMeasure` data at $x,j(x)$ with orbital
image measures $\mu,\nu$, respectively. These are the pushforwards
from left quotients by the centralizers under $h\mapsto h^{-1}xh$
and its analogue at $j(x)$. Require `WithImage` on both sides. Thus
the quotient measures are compatible with the ambient measures and
right invariant Haar measures on the centralizers whose images under
inclusion are $\sigma,\tau$.

For finite nonnegative $a,b$ assume
$$
  ((h,z)\mapsto j(h)t(z))_*(dm\otimes\rho)=a\,dg,
  \qquad j_*\sigma=b\,\tau.
$$
Then
$$
  b\,((y,z)\mapsto t(z)^{-1}j(y)t(z))_*(\mu\otimes\rho)=a\,\nu.
$$

For Iwasawa coordinates $t$ can multiply a radical variable by a compact
variable. Both measure identities in the hypotheses still have to be
verified in each application. The conclusion keeps both factors and
requires no division or injectivity assumption on $j$.
