# Test functions and individual characters on the outer orthogonal coset

`Langlands.Endoscopy.Outer.outerCosetTrace` proves
[`CosetTraceStatement`](CosetTraceStatement.md). It combines the support
condition in [`ECR.Spectrum.Support`](../ECR/Distribution.md) with the
[restriction formula for a translated test](../Tempered/CosetRestrictionProof.md).

## Recovering the subgroup test

Write $G$ for the local group at the key $x$ and $H$ for its open identity
subgroup. By `PacketTable.group_eq`, the positive degree at $x$ gives the
degree hypothesis of `PacketTable.components`. The even orthogonal kind
then gives $[G:H]=2$. Since $s$ lies outside the plus subgroup, the support
condition reduces to $f|_H=0$.

Fix $\varepsilon\notin H$. Write $E$ for extension by zero and $T$ for
left translation, so that $(T F)(y)=F(\varepsilon^{-1}y)$. For $y\in H$,
the element $\varepsilon^{-1}y$ lies outside $H$, hence $T E\varphi$
vanishes on $H$ for every subgroup test $\varphi$.

Conversely, given $f$ vanishing on $H$, take
$$
  \varphi=(T^{-1}f)|_H,\qquad \varphi(h)=f(\varepsilon h).
$$
An open subgroup is closed, so `SchwartzBruhat.restrictClosed` gives a
compactly supported locally constant test. On $H$, $E\varphi$ agrees with
$T^{-1}f$ by restriction. For $y\notin H$, `Subgroup.mul_mem_iff_of_index_two`
gives $\varepsilon y\in H$, so both functions vanish at $y$. Thus
$E\varphi=T^{-1}f$ and $T E\varphi=f$. Any other solution has the same
zero extension, and `SchwartzBruhat.extendZero_injective` gives uniqueness.

## Evaluating an individual character

Let $\mu$ be the given Haar measure on $G$ and $\nu$ its pullback along
$H\hookrightarrow G$. Openness gives local compactness of $H$ and makes
$\nu$ a Haar measure. The chosen model $\rho$ of each class $\pi$ is
admissible, and `Renard.CompactRepresentation.isAdmissible_restrict_openSubgroup`
gives admissibility of its entire restriction. With $A=1$,
`Tempered.cosetRestriction` inserts $A\circ\rho(\varepsilon)=\rho(\varepsilon)$
on that restriction. By `BaseChange.twistedDistribution_one` the ambient
side is the ordinary character. In the order used by `cosetTrace`, this is
$$
  \Theta_\pi(T E\varphi)
    =\operatorname{tr}\!\left(\rho|_H(\varphi)\circ\rho(\varepsilon)\right),
  \qquad \rho|_H(\varphi)=\int_H \varphi(h)\rho(h)\,d\nu(h).
$$
Cyclicity for the finite-rank integrated action gives the equivalent order
with $\rho(\varepsilon)$ on the left. The index two enters the support
argument only. The pullback measure introduces no extra factor in this trace.
