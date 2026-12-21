# Integrating a function of the height difference over a compact open subgroup

Waldspurger, *Endoscopie et changement de caractéristique : intégrales
orbitales pondérées*, Ann. Inst. Fourier 59 (2009), no. 5, §6.9, proof of
Proposition 6.9, pp. 1807–1809, meets the integral

\[
(15)\qquad \int_{G_{d,v}} u^G_Q\bigl(H_{Q_d}(\tilde\psi_{F,d'}(r'u'n'_F y')\,\nu_F\,x)
  - \psi(H'_{Q'_{d'}}(r'u'n'_F y'))_L\bigr)\,dx .
\]

He removes \(r'u'\in Q'_{d'}\) with the Levi compatibility (16) of heights,
writes \(\tilde\psi_{F,d'}(n'_F y')\,\nu_F=\mu_F\nu_F x_1\) with \(x_1\) in the
compact open subgroup \(G_{d,v}\) (consequence of (17)), changes variables, and
obtains \(\chi(H'_{Q'_{d'}}(n'_F y'))\) for the function

\[
\chi(H')=\sum_{H\in\mathfrak a_L} u^G_Q\bigl(H-\psi(H')_L\bigr)\,
  \bar\mu_{Q,\mu\nu,v}(H),
\]

where \(\bar\mu_{Q,\mu\nu,v}(H)\) (his §4.6) is the measure of the set of
\(x\in G_{d,v}\) with \(H_Q((\mu\nu)_F x)=H\), for the measure of total mass one
on \(G_{d,v}\). This module defines \(\chi\) and proves the evaluation of (15)
for the parabolic pairs of `Langlands.Endoscopy.Weighted.LeadingHeight`.

## Setting

`F` is a nonarchimedean local field, `G` and `G'` are group schemes over `F`
with integral models `B` and `B'`, and `E : ParabolicPair B B' ψ j j'` is a
parabolic pair of `Langlands.Endoscopy.Weighted.LeadingHeight`: a parabolic
`E.Q` of `G` with Levi `L`, a parabolic `E.Q'` of `G'` with Levi `L'`, and the
restriction `characterRestrict E.levi` of rational characters from `L` to
`L'`, which transports a height `H'` for `Q'` to \(\psi(H')_L\). The rational
points of `G` carry the topology, Borel structure and Haar measure
`RationalLie.groupHaar B` used by `Langlands.Endoscopy.Weighted.FacetHeightMass`.

## Definition

`ParabolicPair.heightCharacter E K m u H'`, for a subgroup `K` of the rational
points of `G`, a point `m`, a function `u` from heights for `Q` to a real
vector space `V`, and a height `H'` for `Q'`, is the finite-support sum

\[
\sum_H \mathrm{heightMass}_Q(K,m,H)\cdot u\bigl(H - H'\circ\mathrm{res}\bigr),
\]

where `LocalParabolic.heightMass K m H` (module `FacetHeightMass`) is the
Haar measure of \(\{x\in K : H_Q(mx)=H\}\) divided by the measure of `K`. For
`K` the group \(G_{d,v}\) and \(m=(\mu\nu)_F\) this is Waldspurger's
\(\chi(H')\) (with values in a real vector space instead of \(\mathbb C\)).
The sum is a `finsum`; for `K` compact only finitely many `H` have nonzero
mass (`LocalParabolic.height_range_finite`, `LocalParabolic.heightMass_zero`).

## Results

- `ParabolicPair.heightCharacter_mul_mem`: for `k ∈ K`,
  `E.heightCharacter K (m * k) u H' = E.heightCharacter K m u H'`. The proof
  writes the set \(\{x\in K : H_Q(mkx)=H\}\) as the preimage of
  \(\{y\in K : H_Q(my)=H\}\) under left multiplication by `k` and uses the left
  invariance of the Haar measure (`measure_preimage_mul`). This is the step
  from \(\mu_F\nu_F\) to \((\mu\nu)_F\) on p. 1809, which uses
  \(\mu_F\nu_F\in(\mu\nu)_F G_{d,v}\).

- `ParabolicPair.integral_heightDifference`: assume
  `HeightDifferenceInvariantStatement` (the invariance of the height
  difference under left multiplication of `g'` by points of `Q'`, the form of
  (16) used on p. 1808), `G'` connected reductive, and `K` compact open. Let
  `b` be a rational point of `E.Q'.P`, `g'` a rational point of `G'`, and
  `s t x₁` rational points of `G` with `x₁ ∈ K` and
  `ψ(g') * s = t * s * x₁`. Then for every `u` with values in a real Banach
  space,

  \[
  \int_K u\bigl(\mathrm{heightDifference}_E(b\,g',\ s x)\bigr)\,dx
   = \mathrm{mes}(K)\cdot \chi_{K,ts}\bigl(H'_{Q'}(g')\bigr),
  \]

  where `b` is viewed in \(G'(F)\) through `E.Q'.p`, `E.heightDifference g' h` is
  \(H_Q(\psi(g')h)-\psi(H'_{Q'}(g'))_L\) and \(\chi_{K,ts}\) is
  `E.heightCharacter K (t * s) u`. With \(b=r'u'\), \(g'=n'_F y'\),
  \(s=\nu_F\), \(t=\mu_F\), \(K=G_{d,v}\) this is the evaluation of (15) on
  pp. 1808–1809; the factor \(\mathrm{mes}(K)\) appears because the Haar
  measure is not normalized on `K`.

  Proof: `HeightDifferenceInvariantStatement` removes `b`, and the hypothesis
  on `x₁` turns the integrand into \(u(H_Q(ts\,x_1x)-\psi(H'_{Q'}(g'))_L)\).
  Left invariance of the Haar measure (`integral_mul_left_eq_self`, applied to
  the indicator of `K`, which is stable under left multiplication by `x₁`)
  replaces \(x_1x\) by \(x\). `LocalParabolic.integral_heightMass` then writes
  the integral as \(\mathrm{mes}(K)\) times the finite sum of
  \(\mathrm{heightMass}_Q(K,ts,H)\,u(H-\psi(H'_{Q'}(g'))_L)\) over the finite
  range of heights, and the `finsum` defining `heightCharacter` agrees with
  this sum because the masses outside that range vanish.

## Scope

This file does not prove `HeightDifferenceInvariantStatement`; the theorem
takes it as a hypothesis. It does not construct the element
\(\mu\) of (17) or the point \(x_1\): the relation
`ψ(g') * s = t * s * x₁` is a hypothesis.
