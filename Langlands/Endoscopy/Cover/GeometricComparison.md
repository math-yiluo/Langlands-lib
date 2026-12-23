# The geometric character in the toral comparison

`GeometricComparisonStatement` assumes `DifferenceCoverStatement` and
`ComparisonRootsStatement`. Take maximal tori identified over $F$, split
over a Galois extension $K$, and use the cover datum $D$ on the roots of
$G$ outside the transported roots of $H$. Assume the character formulas on
$D$. Continuous $\chi$-data for $G$ then give a unique genuine character
$\theta$ of the signed cover for this difference.

Use coordinates over a further extension $E$ with the absolute pushouts
and `ComparisonAt` of `GaugeLimit`. In the application $K/F$ is finite and
$E$ is a separable closure. For each choice of Weil representatives and
gauge $p$ there is exactly one parameter cochain $r$ for the pushout
cocycle $t_p$ whose restriction to the $K$-coordinates is the $\chi$-data
cochain. For every comparison isomorphism $e$ from this pushout to the
signed cover there is a genuine character $\psi=\theta\circ e$ satisfying
`HasFiniteParameter` for $r$. The uniqueness here fixes the finite cochain
itself, including the representatives and gauge.

At a point regular for the difference roots, a tuple with the prescribed
$a$-data differences exists. Each tuple with the required symmetric
differences has a unique fibre product representative of the prescribed
form. Write $y$ for its class with sign $1$. It projects to the original
point. `CoverDatum.ToralValue` says that $\psi(e^{-1}y)=\Delta_{II}$ and
gives the following consequence of `IsToralComparison`. For any genuine
pinning pairing $d$ on the signed cover, scalar $\epsilon$ and compatible
pair $b=(b_x,b_1)$ over that point,
$$
\epsilon\,d(y)^{-1}\Delta_{II}\,\eta_3(b_1)
 = \Delta'_x(b_x)\,\mu_1(b).
$$
Here $\Delta'_x$ is `primeOnTorus` for $d\circ e$ and the relative character,
with scalar $\epsilon$. It satisfies `IsPrimeOnTorus`, including independence
of the root lift. The auxiliary character $\eta_3$ and comparing character
$\mu_1$ enter through the toral comparison hypothesis. Identifying $d$ with
a splitting invariant pairing and $\eta_3$ with the third factor requires
additional input.

This combines the gauge comparison of Kaletha, *Covers of reductive groups
and functoriality*, arXiv:2209.14357v2, Proposition 2.8.1 (pp. 40–41), with
(4.3.3)–(4.3.4) on p. 63 and the $\chi$-character calculation in the proof
of Proposition 4.5.1 (pp. 66–68). The finite cochain is the one in Kaletha,
*On L-embeddings and double covers of tori over local fields*, §3.4,
Definition 3.4.5.
