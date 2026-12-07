# The unipotent Cayley homeomorphism

`chartUnipotentCayleyStatement` uses the finite Cayley series with parameter
\(1/2\). The statement has no hypotheses on the chart beyond its data. The
series identities (the Cayley relation \(F_r(X)(1-rX)=X\), preservation
of depth one, and the inversion \(F_{-r}(F_r(X))=X\)) come from
`upperMatrixCayley`. Membership in the unipotent subgroup is tested by
`mem_chartUnipotent`. The forward matrix \(C(X)=1+F_{1/2}(X)\) has
inverse \(C(-X)\), by the Cayley relation and the finite geometric sum
identity `one_sub_mul_upperGeometricSum` of `UpperMatrixFiltration`.

Compatibility of the series with the transported involution \(\theta\)
is proved in this module, not in `upperMatrixCayley`: the private lemma
`involution_series` gives \(\theta(F_r(X))=F_r(\theta X)\), because
\(\theta\) reverses products and reversing a product of powers of the
same matrix preserves that product. For skew
\(X\), this makes \(\theta(C(X))\) the inverse of \(C(X)\) and gives a
local point with multiplier one. Triangular depth gives the Borel and
diagonal conditions for membership in `chartUnipotent c`.

For a unipotent point with matrix \(U\), the difference \(U-1\) has depth
one, and the inverse polynomial gives \(X=F_{-1/2}(U-1)\) with \(C(X)=U\).
The isometry equation gives \(\theta(U)=C(-X)\). Applying the inverse
polynomial to this identity proves \(\theta(X)=-X\). The two series
identities then prove the inverse laws; the law on local points also
uses that both points have multiplier one (`points_ext`). All the matrix formulas are
continuous finite polynomials. The polynomial for \(C(-X)\) gives
continuity in the inverse component of the units topology, and the chart
homeomorphism transfers continuity to the local points.
