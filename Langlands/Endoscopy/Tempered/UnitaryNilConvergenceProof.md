# Convergence for nilpotent unitary orbits

`Langlands.Endoscopy.UnitaryRegular.unitaryNilConvergence` proves
`UnitaryNilConvergenceStatement` for the spectral topology on $E=F[\sqrt a]$.
The conjugate transpose is a continuous $F$-linear anti-homomorphism on the
matrix algebra. With the signed antidiagonal as the invertible Gram matrix,
`Tempered.isometryExponential` supplies the exponential chart from the
rational Lie algebra to the unitary group in `UnitaryRegular.NilConvergence.chart`.

The skew matrices are closed under commutators. The half-trace
$t(u)=\operatorname{Tr}_{E/F}(u)/2$ makes $t(\operatorname{tr}(zy))$
separating on this Lie algebra by `unitaryTrace`. Complete the given
nilpotent element $x$ to a triple by `Generic.UnitaryLowerRank.triple`.
Use `Tempered.relativeWeights` to get the natural grading over $E$,
filtration duality over $F$ and the lifting of each positive step by
$[x,-]$. The left quotient by the filtration stabilizer is compact by
`unitaryGradedCompact`.

The action and Haar properties follow from `Generic.unitaryAction`.
Apply `Tempered.relativeConvergence` to obtain integrability and the
distribution for any compatible quotient measure. Finally the stabilizer
is closed by continuity of the action, and its Haar measure is right
invariant by `Generic.unitaryOrbit`. Choose such a Haar measure and use
`compatibleMeasureExists` with the original group measure. The universal
assertion applied to this choice gives the required `Generic.QuotientOrbital`.

The auxiliary results are public in the namespace
`UnitaryRegular.NilConvergence`: `comm` (closure of the rational Lie
algebra under commutators), `halfTrace` (the $F$-linear map
$u\mapsto\operatorname{Tr}_{E/F}(u)/2$), `nondegenerate` (the pairing
$t(\operatorname{tr}(zy))$ separates the rational Lie algebra) and `chart`
(an open partial homeomorphism from a neighbourhood of $0$ in the rational
Lie algebra to the unitary group, sending $0$ to $1$ and $z$ to its matrix
exponential).
