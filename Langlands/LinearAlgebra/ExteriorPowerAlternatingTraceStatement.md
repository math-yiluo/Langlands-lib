# The determinant and the alternating exterior-power trace

`Langlands.LinearAlgebra.ExteriorPowerAlternatingTraceStatement` is the identity
`det(1 − A) = ∑_{q=0}^{dim E} (−1)^q tr(Λ^q A)` for an endomorphism `A` of a
finite-dimensional vector space `E` over a field. In degree zero the summand
is `1`, including when `dim E = 0`.

The diagonal entries of `Λ^q A` in an exterior-power basis are the principal
minors of order `q` of the matrix of `A`. The characteristic polynomial
collects these sums with alternating signs, and evaluation at `1` gives the
identity. In Labesse's compact Euler–Poincaré trace formula, it expresses the
character of the alternating exterior powers of the tangent representation
as a determinant. See J.-P. Labesse, *Pseudo-coefficients très cuspidaux et
K-théorie*, Math. Ann. 291 (1991), §7, proof of Proposition 12, p. 615
(`labesse-1991-pseudo-coefficients-tres-cuspidaux`, SHA-256
`dd9de6d6e201eba79be88239c926c698a815a3a1a4712f3308437b153fc7926a`).
