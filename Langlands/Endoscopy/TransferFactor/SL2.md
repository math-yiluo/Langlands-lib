# The elliptic norm-one torus in SL₂

`SL2TransferStatement` compares the product in Langlands–Shelstad (1987),
§1.1, pp. 2–4, with the quadratic-coordinate formula and with
Labesse–Langlands (1979), §2, pp. 729–731, (2.5.1). The scalar of the
relative formula (1.1.1) is tracked through a pinning parameter and a
reference element.

## Coordinates and hypotheses

Let $E=F(\omega)$ with $\omega^2=d$ nonsquare in a field of characteristic
zero. Write $z=a+b\omega$ for a point of $E^1$. In eigenvalue coordinates
`SL2.point` sends $n$ to $z^n$. The roots of $G$ are $2,-2$, those of $H$
form the empty set. The dual torus `SL2.j` evaluates at $1$ and maps into
the three-dimensional matrix model of
[`SL2EllipticTorus`](../Data/SL2EllipticTorus.md). The subgroup defining
that datum is the open kernel of index two of the given Weil projection
$q$ to $\operatorname{Gal}(E/F)$. The section on the endoscopic side
is the Weyl homomorphism of that model.

`SL2.Choice` supplies the projections, lifts, lattices with their root
pairings and bases, simple root maps, data and torus pairing.
`SL2.IsChoice` imposes the rank-one conditions, rationality, and
compatibility of the a-data and χ-data with $a_2=2\omega s$ and
$\chi_2=\chi$. For each $u\in E^\times$, the lift $w_u$ lies in the
kernel and the Weil character at root 2 takes value $\chi(u)$ there.
Existence of a [ΔIII₂ value](DeltaIIITwo.md) at the identity supplies
the splittings, χ-embeddings and comparison, together with the pairing
laws. `SL2.CocycleLaw` assumes the cocycle assertion of §§2.6, 3.5 for
these comparisons. `SL2.BaseChange` assumes the torus base change
identity used in §1.1, p. 4, in the form
$\langle c,u/\bar u\rangle=c(w_u)(1)$ for comparison cocycles.
The local inputs are [LocalClasses](../EllipticSL2/Local.md) for the
quadratic norm quotient and rational classes, and
[IsChi](../EllipticSL2/Chi.md) for the extension of its sign $\kappa$.
These are hypotheses. The statement does not construct local reciprocity
or establish the existence of the choices.

## Comparison

`SL2.deltaZero` uses the two Tate signs in the quadratic coordinates of
§1.1. It pairs the first diagonal entry of the
[splitting matrix](../EllipticSL2/Splitting.md) by $\kappa$ and takes the
inverse relative sign as $e=\kappa(\delta_{12}/b)$, since signs are
self-inverse. These are explicit norm-quotient formulas. The other
three terms use `deltaII`, `deltaIIITwo` and `deltaIV` directly.
For a matching pair ($b\ne 0$ and $\operatorname{tr}\delta=2a$), with
pinning parameter $t\in F^\times$, the comparisons give

$$
\Delta_0=\kappa(4dst)\,\chi\left(\frac{z^2-1}{2\omega s}\right)
\, e\,\chi(z)^{-1}\, |(\operatorname{tr}\delta)^2-4|^{1/2}
=\kappa(-1)\kappa(t)\kappa(b)\, e\, |(\operatorname{tr}\delta)^2-4|^{1/2}.
$$

The torus value $\chi(z)^{-1}$ is asserted on all of $E^1$, both as a
witness and for the chosen value. The product is extended by zero off
matching pairs. For an absolute value $v$ and $L^2=\kappa(-1)$,
`SL2.Agrees` gives $L^{-1}\Delta_0=\kappa(t)$ times the
[normalized factor](../EllipticSL2/Factors.md). For a matching pair it
also gives one conjugator $g$ with $g^{-1}M_{LL}(z)g=\delta$ such that
for every reference $r=r_0+r_1\omega\in E^\times$ with $r_1\ne 0$,

$$
\kappa(t)\,\mathrm{llFactor}(v,L,r,z)\,\kappa(\det g)
=\kappa(-r_1)\,L^{-1}\Delta_0.
$$

The minus sign records the basis permutation in the
[Labesse–Langlands convention](../EllipticSL2/LabesseLanglands.md).
