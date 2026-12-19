# Real directions and finite relative index in a complex dual torus

`realDualTorus` proves `RealDualTorusStatement D B` using the [identity-component formula](DualNeutralAnnihilatorProof.md).
The proof supplies the lattice calculations for the products, projections and
ellipticity tests in Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§6.3, (9), (10), (14), (15) and (18), as formulated in
[RealDualTorus](RealDualTorus.md).

## Products and projections

Write $A^\perp$ for the complex characters of an abelian group $Y$ that
are trivial on $A\le Y$. Let $f:X\to Y$ be an additive homomorphism.
A character of $X$ trivial on $f^{-1}(A)$ descends to the image of $X$
in $Y/A$. By `Langlands.Topology.exists_complex_character_extension`, it
extends to $Y/A$ because $\mathbb C^\times$ is divisible. Pulling back to
$Y$ gives a character in $A^\perp$ with the prescribed restriction.

For $C\le Y$, apply this argument to the inclusion $C\to Y$ and the
restriction of $\chi\in(A\cap C)^\perp$. The extension $\psi$ belongs to
$A^\perp$ and $\chi/\psi$ belongs to $C^\perp$. Both factors are trivial
on the intersection, giving equality in `latticeAnnihilator_inf`. A lattice
element vanishes on a sum of real subspaces exactly when it vanishes on
each summand. Thus `realSubtorus_sup` follows from this product formula.

For a general $f$, the extension argument gives the reverse inclusion in
`map_latticeAnnihilator`, the equality $f^*(A^\perp)=(f^{-1}A)^\perp$.
A lattice element $x$ vanishes on the precomposed directions $v\circ f$
exactly when $f(x)$ vanishes on the original directions $v$. This proves
`map_realSubtorus`. Neither calculation requires rationality of the real
subspaces.

## Real directions and saturation

For $S=A^\perp$, every direction of $S$ vanishes on $A$. Conversely, if
$v:Y\to\mathbb R$ vanishes on $A$, the character $\exp\circ v$ belongs to
$S$. Every lattice element trivial on $S$ therefore has real exponential
value one under $v$, so its image under $v$ is zero. This proves
`mem_torusDirections_latticeAnnihilator`.

Every such $v$ vanishes on the saturation $A^{\rm sat}$ by torsion-freeness
of $\mathbb R$. If $y\notin A^{\rm sat}$, its class in $Y/A$ generates an
infinite cyclic subgroup. The homomorphism sending this generator to $1$
extends to $Y/A$ by Baer's criterion for the divisible group $\mathbb R$.
The pullback vanishes on $A$ and detects $y$. Thus the vanishing lattice
of the directions of $S$ is exactly $A^{\rm sat}$.

## The neutral component and the index test

The theorem `dualNeutralAnnihilator` gives
$S^0=(A^{\rm sat})^\perp$ with finite index in $S$. The preceding equality
identifies $S^0$ with the subtorus of the directions of $S$.

If $n=[S:S\cap R]$ is finite, then $t^n\in R$ for every $t\in S$.
For any lattice element $y$ trivial on $R$, the multiple $ny$ is trivial
on $S$. A direction of $S$ therefore vanishes on $ny$ and hence on $y$.
This implication holds for arbitrary subgroups. Conversely, if $R=C^\perp$
and every direction of $S$ is a direction of $R$, then $C$ vanishes on
all the directions of $S$. Thus $S^0\le R$, which proves finiteness of
$[S:S\cap R]$. In Lean this is `R.relIndex S ≠ 0`.
