# Removing the semisimple factor without changing the orbital ratio

`Langlands.Stabilization.Geometric.rationalUnipotentRatio` proves
`RationalUnipotentRatioStatement`.

Let $x$ be the rational representative of the orbit and $s$ its rational
semisimple factor. Since the orbital class has basis index in
$\Gamma_{\mathrm{unip}}$, the forward direction of the first equivalence
in `rationalUnipotentOrbit` gives a rational central unit $z$ whose image
$E(z)$ in the component satisfies: $E(z)^{-1}x$ is unipotent. The
equivalence `Descent.RationalOrbit.unipotent_normalize_iff` identifies
$E(z)$ with $s$. Thus $u=s^{-1}x$ is unipotent, which is the first
conclusion.

The levels are hyperspecial outside $S$, $\zeta$ is trivial on bounded
elements outside $S$, and $S$ contains the archimedean places (a field
of `Descent.RationalOrbit`). Hence `centralUnitCharacter` gives
$\zeta_S(z_S)=1$, where $z_S$ is the image of $z$ at the places of $S$.
Apply `orbitalRatioTranslate` with $t=z_S^{-1}$ to the point $x_S$ and
the measure $m$. The scalar $\zeta_S(t)^{-1}$ in both the orbital
integral and the ratio formula is then $1$. The point $k x_S$ it
produces, with $k$ the image of $t$, belongs to the height domain.
Compatibility of localization with the central embedding,
`GlobalCentralTorus.embedAt_rationalAt`, together with $E(z)=s$,
identifies $k x_S$ with $u_S$.

The translation theorem supplies a quotient measure $m_0$ for $u_S$ with
`HEq m₀.ν m.ν`, which gives the existence clause. If $m'$ is another
quotient measure for $u_S$ with `HEq m'.ν m.ν`, then
`OrbitalLift.QuotientMeasure.eq_of_heq` shows $m'=m_0$: the underlying
Borel measures are equal by transitivity of heterogeneous equality, and
the remaining fields are proofs. The integral identity
$O_{u_S,m'}(f)=O_{x_S,m}(f)$ and the equivalence of the ratio conditions
with the same $a$ therefore hold for every such choice.
