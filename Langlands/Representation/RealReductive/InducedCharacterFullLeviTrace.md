# The trace of induction from the full Levi

When the Levi is all of \(G\), its zero Levi \(M\) identifies with \(^{0}G\),
and \(^{0}M=M\). The resulting equivalence `fullLeviSliceEquiv` transports the
inducing character to \(^{0}G\). The discriminant of the Levi agrees with the
ambient discriminant, and the zero Levi has the ambient discriminant restricted
to \(^{0}G\).

The Lie algebra equivalence preserves commutation and the common adjoint
involution on the ambient algebra. It carries the split Lie component of \(M\)
into that of the zero reductive group, which is trivial. Smooth tests on
\(^{0}G\) therefore pull back to tests for \(M\), using smoothness in the
exponential charts and the homeomorphism for compact support.

The Haar measure pushed forward from \(^{0}G\) differs from the original Haar
measure on \(^{0}M\) by a positive scalar. Rescaling the measure rescales the
integrated operator and the trace pairing by the same scalar. After the change
of variables, the evaluation equivalence intertwines the vectorwise integrals,
so `hasTraceOn_fullLevi` gives the trace of the normalized induced
representation against the transported character.
