# The normalized spin trace

For \(s\in\operatorname{Spin}(m)\) in the model `RealCliffordSpin`, let \(a\)
denote its Clifford unit and \(U\) its projected rotation. We define
`realSpinTrace` by \(\tau(s)=p(a)\), using the scalar coordinate \(p\) of
`KPTraceCliffordAverage`. This gives a continuous real function, equal to
one at the identity. The topology of `CompactSpinTopology` makes the unit
coordinate continuous and \(p\) is linear in the module topology.
Reversion gives the inverse of \(a\), so \(\tau(s^{-1})=\tau(s)\). The
sum of the squares of the coefficients of \(a\) is
\(p(\operatorname{rev}(a)a)=1\), giving \(|\tau(s)|\le 1\).

The following calculation derives the determinant identity used for the real
column weight. For any even \(x\) and any \(y\) in the Clifford algebra,
the trace of \(z\mapsto xzy\) in the monomial basis is
\[
 \sum_S p(\operatorname{rev}(E_S)xE_S y) = 2^m p(x)p(y).
\]
Indeed the pairing extracts the coefficient at \(S\), then the sum of
conjugations is the scalar \(2^m p(x)\). Setting \(x=a\) and \(y=1\) identifies
\(\tau\) with the normalized trace of left multiplication on the full
Clifford algebra. Thus \(\tau(st)=\tau(ts)\).

Setting \(x=a\) and \(y=a^{-1}\) gives \(2^m\tau(s)^2\) for the trace of
conjugation. The conjugated basis monomial is the ordered product of
the corresponding rotated vectors. These form part of an orthonormal
basis, so the Clifford to exterior linear equivalence takes that monomial
to their wedge product. Its coefficient at \(S\) is \(\det U_{S,S}\).
The proof adapts the exterior coordinate calculation of `DualExteriorTrace`
to real coefficients, using the pairing of exterior powers and reindexing by
the order isomorphism from \(\operatorname{Fin}(|S|)\) to \(S\).
Summing the principal minors by `CliffordWigner.det_one_add_eq_sum_minors`
yields `det_one_add_realCliffordSpinProjection`,
\[
 \det(1+U)=2^m\tau(s)^2 .
\]
