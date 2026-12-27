# Central averaging for smooth auxiliary tests

`Langlands.Endoscopy.Transfer.Archimedean.CentralAverageStatement` concerns
the test space `auxiliaryTests` of `Archimedean`. Take a real or complex
field in the `RCLike` sense and an auxiliary extension
$C\overset{i}{\longrightarrow} J\overset{\pi}{\longrightarrow} H$
as in `SimultaneousTransfer.Auxiliary`. The rational points of $J$ carry
a finite dimensional real Lie group structure for their given topology.
Write $\chi$ for the character in the stable data. Fix any Haar measure
$dc$ on $C(F)$.

The statement asks for a surjective complex linear map given by
$$
A_\chi f(y)=\int_{C(F)}\chi(c) f(i(c)y)\,dc.
$$
Here $f$ ranges over compactly supported smooth complex functions on
$J(F)$. The target consists of smooth functions transforming on the left
by $\chi^{-1}$ under $C(F)$ with support projecting into a compact
subset of $H(F)$. Moreover for any $p\in J(F)$ and any open neighborhood
$U$ of $\pi(p)$ there is a target function equal to one at $p$ whose
nonzero locus lies in $\pi^{-1}(U)$.

This is an internal analytic statement motivated by localization of
stable orbital integrals. Translation in the Haar integral accounts
for the inverse character. The closed central embedding bounds the
integration variable on compact neighborhoods. For surjectivity one can
normalize a compact cutoff on a compact lift of the projected support by
its unweighted average. For localization one can shrink the cutoff near
$p$ until the real part of the character on the contributing part of the
fiber is positive.
