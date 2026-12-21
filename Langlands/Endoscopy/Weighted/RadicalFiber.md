# Moving Levi orbits in radical coordinates

`RadicalFiberStatement` isolates the use of product coordinates before
the unipotent substitution of Arthur, *The local behaviour of weighted
orbital integrals*, §6, pp. 250–252. Its application is to the deformation
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, pp. 194–196. It is a conditional integral identity. It
neither constructs the coordinate systems nor proves the identity.

A `MovingOrbit` gives the following function of the central parameter
$b$, using a fixed subgroup $H$ stabilizing each $p_b$ and a character
trivial on $H$.

$$
J(b)=\delta(b)\int_{H\backslash M}f(g^{-1}p_b g)\omega(g)v_b(g)\,d\nu.
$$

The weight $v_b$ is left $H$ invariant. The test is fixed and the
integrability assumption concerns the integrand before multiplication
by $\delta(b)$, for $b$ sufficiently near one in general position.

`MovingOrbit.Cover` writes $\nu$ as a finite sum of measures. For each
`Piece`, the measure is the pushforward of the product $dy\,dx\,dn$ of
an `OrbitChart` $C$ under

$$
(y,x,n)\longmapsto H r(x)j(n)k(y),
$$

where $j$ is a homomorphism on the rational points of the chart group.
Put $g=r(x)j(n)k(y)$. Near one in general position, the test times the
character at $g$ must agree almost everywhere in successive coordinates
with `C.pull`, which evaluates the chart test at
$n^{-1}(a(b)\xi(x))n$. On its nonzero locus the weight must equal
$v_b(r(x)j(n))$. This latter weight must satisfy `LeviData.Corrects`,
with the extremal vector realization, denominators, bounds and root
hypotheses in `correctedTerms`. Finally $\delta(b)$ must equal a fixed
complex multiple of the chart discriminant factor `R.factor b` on the
same generic germ.

The conclusion states that $J$ agrees generically with an element of
the complex span of `correctedTerms`. Indeed, each piece is dominated
by the sum measure, so the integrability hypothesis permits pulling
back and using Fubini in the order of `RadicalOrbit.term`. The stated
pointwise comparisons identify the successive integrals with
`C.orbital` times the fixed scalar. Finiteness allows a common generic
neighborhood for all pieces, including when their degree bounds differ.
