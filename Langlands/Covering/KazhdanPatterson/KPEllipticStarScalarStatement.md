# The corrected star lift on scalar translates of elliptic roots

`KPEllipticStarScalarStatement` isolates the identity
\[
  (\zeta I_r x)^* = x^*\qquad (\zeta\in\mu_n(F))
\]
when \(x^n\) is regular elliptic in \(\mathrm{GL}_r(F)\). This is an equality in the cover.
Projection to the base group would give only the equality of the two \(n\)-th powers.

The field is a nonarchimedean local field of characteristic zero containing a primitive
\(n\)-th root of unity, with \(n\ne 0\) and \(r>0\). The cover is the twist by the integer
\(c\) of `steinbergKPCocycle hc ψ n hn hA H 0`. Its Steinberg kernel is central, and the
coefficient homomorphism sends the torus defects to the inverse of \(H\), where \(H\) is
the Hilbert norm-residue pairing or its inverse. The star map is `kpTwistedStarMap` from
`KPCharacterLift`, including the determinant correction for this twist and the sign in
even degree. There are no representation or splitting hypotheses.

## Origin

This is an intermediate assertion suggested by J. Zou, *Local metaplectic correspondence
and applications*, §3.1, equation (3.2) on p. 9 and Remarks 3.1 and 3.3 on p. 10
(`zou-2023-local-metaplectic-correspondence`, SHA-256
`5f32bb9251dba0101fcdde81f49e265924e6993c30a9c69f578c33768918e69a`).
In the full-group case the summands in Remark 3.3 are indexed by the scalar translates
above. The identity makes each factor \(\epsilon(x^*/t^*)\) equal to one, independently
of the linear character and the Weyl discriminant. Zou gives the simplified sum.
This file states the separate star-map assertion for the Library normalization.
