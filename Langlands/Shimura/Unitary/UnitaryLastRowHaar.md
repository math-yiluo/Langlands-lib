# Haar measure and the unitary last row map

The continuous multiplicative equivalence `unitaryMatrixUnitsEquiv`
identifies the matrix group \(U(k)\) with the unitary subgroup in matrix
units. Transporting Haar through this equivalence preserves its total mass.
Uniqueness on the compact group identifies the transported Haar as a scalar
multiple of its Haar probability. Applying `lintegral_harrisBoundaryLastRow_eq`
to a set indicator gives `measure_preimage_unitaryLastRowSphere`.
If \(q\) is the last row map and \(\nu\) is sphere measure, this says
\(\mu(q^{-1}C) = \mu(U(m+1))\,\nu(C)/\nu(S^{2m+1})\) for measurable \(C\).

For \(B\subset U(m)\) and \(D\) in the domain of a function \(s\) into
\(U(m+1)\), put \(A=\{\operatorname{diag}(b,1)s(x): b\in B,\ x\in D\}\)
and \(C=q(s(D))\). Assume \(A,C\) are measurable and \(q\circ s\) is
injective on \(D\). To prove `measure_unitaryLastRowImage2`, average the
indicator of \(A\) under left multiplication by the upper-left block
against Haar \(\eta\) on \(U(m)\). If \(q(g)\in C\), there is a unique
\(x\in D\) above it and \(g=\operatorname{diag}(a_0,1)s(x)\). The translated
indicator then tests membership of \(aa_0\) in \(B\), so its integral is
\(\eta(B)\) by right invariance. If \(q(g)\) lies outside \(C\), the
indicator vanishes on the entire orbit. Tonelli and left invariance of
\(\mu\) give \(\eta(U(m))\,\mu(A)=\eta(B)\,\mu(q^{-1}C)\), and the last
row pushforward gives the formula.
