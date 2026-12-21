# Independent changes of rational representatives

Push the normalized measures along conjugation and translate on the left
quotient. This implements the choices in `Replete` for separated rows.

This construction derives the representative condition in
`AubertRepresentatives` from the change of variables in
`TraceFormula.TwistedOrbitalConjugation`. For an orbit with representative
$δ$ and twist $θ$, `Orbit.conjugate` replaces $δ$ by $g^{-1}δθ(g)$. The
new centralizer is closed because it is the inverse image of the old one
under $x\mapsto gxg^{-1}$. Its measure is the image by
$x\mapsto g^{-1}xg$. The quotient measure is the image by left translation
by $g^{-1}$. `isCompatible_twistedQuotientConj` gives the Weil formula for
these measures. Pulling back the new integrand gives the old integrand on
each coset, which transfers integrability. The multiplier is unchanged,
and the centralizer measure identity gives the required volume calibration.

For any two indices $i,j$, a conjugation by $x$ relating the new points
would give a conjugation by $g_i x g_j^{-1}$ relating the original points.
Thus separation implies both injectivity of the new list and its own
separation. `Row.conjugate` applies this independently to the two lists
and carries each factor to the new term. `Row.changeConjugate` supplies
the two bijections and the measure and coefficient comparisons.

Every row in the saturation of a separated family is separated by the
definition of `RepresentativeClosure`. The construction above hence applies
again at any such row. Its output remains in the saturation by the closure
rule, proving `replete_saturation`.
