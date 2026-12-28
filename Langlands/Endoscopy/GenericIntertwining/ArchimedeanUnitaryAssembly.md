# A unitary Levi parameter over the real Weil group

The GL factors of a real unitary Levi are complex groups. In the Levi
description of AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, §1.7, this means restriction of scalars.
The following construction derives the two coordinates in the dual group
directly from the multiplication in `RealWeil`.

Write \(p(w)\) for the complex coefficient of \(w=p(w)j^e\), and put
\(q(w)=p(jw)\) (`secondPart`). For complex Weil homomorphisms \(\phi_i\)
and a residual `UnitaryParameter` with left coordinate \(s(w)\),
`unitaryLeviWeil` has coordinates
\[
 ((\phi_i(p(w)))_i,(\phi_i(q(w)))_i,s(w)).
\]
On the complex subgroup the arguments are \(z,\bar z\). At \(j\) they
are \(1,-1\). In particular the second argument includes the contribution
of \(j^2\). Multiplication gives \(p(wv)=p(w)p(v)\) for even \(w\) and
\(p(wv)=p(w)q(v)\) for odd \(w\). Applying this calculation to \(jw\)
gives the other coordinate. The section property of the residual parameter
supplies its crossed multiplication law. Together these prove
`unitaryLeviWeil_mul` with the exchange action `unitaryExchange`.

`unitaryAssembly` composes this cocycle with `unitaryDualMatrix` from
`ArchimedeanUnitaryDual`. Equivariance for `theta`, the identity
`theta_matrix`, and the restricted-weight support of the embedding give
the required `ClassicalAdjoint.Parameter`. Continuity uses continuity of
the two complex coordinates. For bounded GL inputs the range closure
is compact by containment in the product of the compact range closures
and then by continuity of the embedding.

Injectivity recovers the whole labelled tuple. The block and middle
entry lemmas read off the original complex GL matrices on the complex
subgroup and the residual coordinate on the whole Weil group.
`unitaryAssembly_conjugate` embeds each constant GL conjugator in both
slots, along with the residual conjugator. Splitting on the parity of
the Weil element then proves the conjugation identity in the ambient
L-group. These formulas assume the parameter inputs and make no claim
about the correspondence for representations.
