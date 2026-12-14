# Simultaneous trace transfer to the elliptic power locus

For a local cover with projection $p$, `kpEllipticPowerLocus` consists of points
$z$ for which $p(z)$ is regular elliptic and is an actual $n$th power in
$G=\mathrm{GL}_r(F)$. The power condition is imposed before passing to any
quotient by the centre.

`exists_kpEllipticPowerTest` considers a finite family of local character lifts
in positive rank over a nonarchimedean local field of characteristic zero
containing a primitive $n$th root of unity. The pairing is the Hilbert pairing or
its inverse and the twisted cocycle has the prescribed diagonal restriction.
Each ordinary representation has scalar character trivial on $\mu_n(F)$.
Given Haar measures on the two groups and an ordinary test with vanishing
regular nonelliptic orbital integrals, a single covered test supported on
`kpEllipticPowerLocus` has, in each lift, the trace of the original test in the
corresponding ordinary representation.

This is a finite interpolation consequence of the character identity in
`KPCharacterLift`. First `exists_kpEllipticTest_sameTraces` replaces the test
by one supported on the regular elliptic locus. In every neighborhood of a
regular elliptic point one can find a regular elliptic $y$ with $y^n$ regular
elliptic. Openness of the corrected star map there puts $y^*$ in the interior
of the covered locus. All roots of $y^n$ are scalar translates of $y$ by
$\mu_n(F)$. The star lift ratios are one and the scalar hypotheses make each
ordinary character constant on that fibre. Thus the vector of covered character
values at $y^*$ is the ordinary vector at $y$ times

$$\frac{n\,\Delta(y)}{C\,\Delta(y^n)},$$

where $\Delta$ is `kpWeylDiscriminantFactor` and $C$ is
`kpCharacterLiftConstant`. This common multiplier is nonzero.
`HasKPLocalTraceTransfer.exists_test` now gives the claimed equality of traces.
The interpolation only controls the specified finite family.
