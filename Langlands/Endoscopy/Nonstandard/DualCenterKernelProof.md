# The kernel of the isogeny on fixed dual Levi centers

`Langlands.Endoscopy.Nonstandard.DualCenterData.kernel` proves
`KernelStatement D N` in the [simple coroot model](DualCenterCoefficient.md).
Write $U=\Omega\setminus L$ for the orbits omitted from the Levi and
$k_u$ for `N.power u`. By `N.eq_mul`, the image of $k_u$ in $\mathbb Q$
is $n b_u$. Both factors are positive, so $k_u$ is a positive integer.

Let $e$ be the [orbit coordinate isomorphism](OrbitCoordinatesProof.md)
from the fixed center to $(\mathbb C^\times)^U$. For $u\in U$, choose a
label $i$ with $\pi(i)=u$ using `D.onto`. The evaluation law for $e$ at
this label and the definition of `N.jHat` give the identity `hpow`
$$
  e(\widehat j_n z)(u)=(\widehat j_n z)_i=z_i^{k_u}=e(z)(u)^{k_u}.
$$
Thus every label in the same omitted orbit gives the same power equation.

For a target $z$, set $t(u)=e(z)(u)^{1/k_u}$ using the complex power.
Each value is nonzero by `Complex.cpow_ne_zero_iff`, so $t$ is a tuple
of units. Since $k_u\ne 0$, `Complex.cpow_nat_inv_pow` gives
$t(u)^{k_u}=e(z)(u)$. Applying `hpow` to $e^{-1}(t)$ and using injectivity
of $e$ proves that $e^{-1}(t)$ maps to $z$.

For the kernel, `hker` uses $e(1)=1$ and `hpow` to identify membership
with $e(z)(u)\in\mu_{k_u}(\mathbb C)$ for all $u\in U$. Restricting $e$
by `Equiv.subtypeEquiv` and collecting the membership proofs with the
individual coordinates by `Equiv.subtypePiEquivPi` gives a bijection
$$
  \ker\widehat j_n\;\simeq\;\prod_{u\in U}\mu_{k_u}(\mathbb C).
$$
Each `rootsOfUnity (N.power u) ℂ` is finite since $k_u\ne 0$, and $U$
is finite. The bijection therefore proves finiteness of the kernel.
`Nat.card_pi` and `Complex.card_rootsOfUnity` give its order
$\prod_{u\in U} k_u$. Each orbit contributes once, and if $U$ is empty
the unique empty tuple gives order one.
