# Translating an orbital measure by the central torus

`OrbitalRatioTranslateStatement` gives the change of lift in the measure
ratio of Arthur, *A stable trace formula I. General expansions*, §1,
pp. 18–19, (1.4). The identity follows from the inverse central
character of the tests. It applies to all lifts, including singular ones.

Fix a component of the central height domain $H$ over $S$, a point
$x\in H$ and a nonzero right invariant regular Borel measure $m$ on the
left quotient $H_x\backslash H$. Let $k$ be the image in $H$ of
$t\in Z_S$. Since $H_{kx}=H_x$, the same measure can be used on
$H_{kx}\backslash H$. Heterogeneous equality `HEq` compares the two
measures, whose types mention different representatives.

For this measure $m'$ the orbital integral of every test satisfies
\[
  O_{kx,m'}(f)=\zeta_S(t)^{-1}O_{x,m}(f).
\]
The equality uses the total integral of `OrbitalLift.value`. Whenever
the lift $x$ represents an orbital class $c$, the integrals converge on
the test space and their ratio to the basis distribution is
$a\in\mathbb C^\times$, the translated lift has the same properties for
$c$ with ratio $\zeta_S(t)^{-1}a$. The converse also holds. These
conditions are expressed together by `DistributionBasis.OrbitalRatio`.
The measure is independent of the test and the choice of basis.
