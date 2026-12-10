# Central and special unitary Lie subspaces

Let \(B\) be a finite-dimensional simple \(\mathbb Q\)-algebra with center \(E\).
In a basis of \(B\) built from an \(E\)-basis of \(B\) and a \(\mathbb Q\)-basis
of \(E\), left multiplication by \(z\in E\) has \(\dim_E B\) identical
diagonal blocks. Thus `regularTrace_rationalCenter` expresses its trace as
\(\dim_E B\operatorname{Tr}_{E/\mathbb Q}(z)\). The field trace pairing is
nondegenerate because \(E/\mathbb Q\) is separable. Its nonzero multiple is the
restriction of the regular trace pairing to the center, so the center and
`rationalCenterTraceOrthogonal` are complementary.

`mem_rationalCenterTraceOrthogonal_iff` identifies that complement with the
kernel of the reduced trace. It applies the trace descent formula
`Langlands.CentralSimple.eq_trace_mul_reducedTrace` to the regular trace. The
coefficient in that formula is nonzero because the regular trace of \(1\) is
\(\dim_{\mathbb Q} B\). Pairing an element with every central scalar therefore
detects its reduced trace by field trace duality.

The involution preserves both summands by cyclicity and invariance of the
regular trace. If \(X=z+w\) in the central splitting and \(X+\sigma X\) is
central, then \(w+\sigma w\) belongs to both summands and is zero. Applying
this to \(X+\sigma X\in\mathbb Q\) and to \(X+\sigma X=0\) gives the respective
orthogonal decompositions of the similitude Lie algebra and the rational skew
subspace. In both cases the noncentral summand `rationalSpecialUnitaryLie`
consists of the skew elements of reduced trace zero. The central summands
are preserved by Hermitian twisting because the two involutions agree on \(E\).
