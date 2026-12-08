# The standard Borel intertwining operator in diagonal parameters

`kpStandardBorelIntertwiningOperator` specializes the operator
\(M(s,\lambda)\) of Bernstein–Lapid, *On the meromorphic continuation of
Eisenstein series*, §2.2, p. 191, to the standard Borel of the Kazhdan–Patterson
cover over a number field. It takes the tame-level restricted-product
cocycle with commutative coefficients killed by \(n>0\), the canonical
adelic radical lift and a supplied rational homomorphism.

For the comparison, the local extensions are topological groups, the
lifted levels are open almost everywhere, the local projections are local
homeomorphisms, and the rational homomorphism projects to the rational
embedding into the adelic matrix group. The flat family uses the
norm-character deformation and the inducing law in Kazhdan–Patterson,
*Metaplectic forms*, §II.1, pp. 108–109. The diagonal parameter space uses
the character coordinates of Bernstein–Lapid, §2.1, p. 190, and includes
the determinant direction alongside the root-span twists. With additive
Haar measure of covolume one, as in Kazhdan–Patterson, pp. 109–110, the
unnormalized quotient integral is the integral of the flat family over
the positive roots sent negative by \(s^{-1}\) in Proposition II.1.2,
p. 110. The scheme Weyl action sends the Borel
parameter at \(\nu\) to the parameter at \(s\nu\). At a given Iwasawa
diagonal \(t\), the corresponding height power is the Borel height
character at \(s\nu\). Multiplying by this character cancels the inverse
height used in the operator and gives the defining equality of
`IsKPIntertwiningContinuation`. The identity uses the total Bochner
integrals at every parameter.
