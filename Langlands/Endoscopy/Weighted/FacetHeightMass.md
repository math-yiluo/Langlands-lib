# Distribution of Iwasawa heights on a compact open subgroup

Fix a local parabolic `Q` with Levi $M$ and integral model $B$ for the
ambient group $G$. Write $dg$ for `RationalLie.groupHaar B`. For a compact
open subgroup $K$ of $G(F)$ and $n\in G(F)$, put

$$
p(H)=\frac{\operatorname{vol}\{x\in K:H_Q(nx)=H\}}
                 {\operatorname{vol}(K)} .
$$

`LocalParabolic.heightMass` is this number, with heights evaluated on
rational characters of $M$. Given a homomorphism $\rho:K\to Z$,
`jointHeightMass` imposes the additional condition $\rho(x)=z$ in the
numerator. The definitions accept arbitrary subgroups. Their probability
interpretation here uses compactness and openness.

These are normalized versions of Waldspurger, *Endoscopie et changement
de caractéristique — intégrales orbitales pondérées*, §4.6, pp. 1782–1783.
For the parahoric and its reduction, the fiber over $z=\rho(x)$ is
$x\ker\rho$. Left translation identifies the numerator of the joint mass
with the integral over the kernel in that corollary. With the same Haar
measure the two masses thus correspond to $\bar\mu_{Q,n,v}(H)$ and
$\mu_{Q,n,v}(H,z)$, respectively, divided by the parahoric volume.
This formulation concerns one field and makes no comparison of fields.

## Proofs

`height_mul_of_mem_integralPoints` keeps the original parabolic factor in
an Iwasawa decomposition when multiplying on the right by an integral point.
The integral point is implicit here and explicit in
[`LocalParabolic.height_mul_integral`](WeightedCount.md).
Openness of the integral points then gives `locallyConstant_height`.
The translated height has finite range on a compact subgroup by local
constancy (`height_range_finite`). The defining ratio is nonnegative and
vanishes off that range (`heightMass_nonneg`, `heightMass_zero`).

For finite $Z$ and locally constant $\rho$, the fibers at a fixed height
form a disjoint open partition of the height set. Each lies in $K$ and
has finite measure. Finite additivity gives `heightMass_marginal`, which
sums the joint mass over $z$ to obtain $p(H)$.

For any finite set $s$ containing the range and any function $\chi$ to
a complete real normed space, `integral_heightMass` proves

$$
\int_K \chi(H_Q(nx))\,dg(x)=
  \operatorname{vol}(K)\sum_{H\in s}p(H)\,\chi(H).
$$

The proof expands the integrand extended by zero into a finite sum of
indicators of measurable finite-volume fibers times constants, integrates
each term, and cancels the positive volume of $K$. Taking the constant
real function $1$ gives `sum_heightMass`.
