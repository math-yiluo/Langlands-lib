# Evaluation of the two-block compact denominator

Let \(\Delta_0,\Delta_1\) be the two segments, with lengths \(m_0,m_1\), and
write \(k=\min(m_0,m_1)\), \(h=(m_0+m_1-2)/2\), and \(d=\operatorname{rank}(\Delta_0)\).
With \(q\) the residue cardinality and \(\omega_i\) the centered uniformizer
scalar of \(\Delta_i\), `segmentPairCentralDenominator` is
\[
 B(X)=\prod_{j=0}^{k-1}
 \left(1-(\omega_0/\omega_1)^{j+1}(Xq^{-(h-j)})^{d(j+1)}\right).
\]
`DiscretePairCompactDenominatorEvaluationStatement` says that at block
parameters \(s_0,s_1\) the compact denominator specializes to
\(a^{k}B(q^{-(s_0-s_1)})\), where \(a\) is the open-cell uniformizer scalar
of the second segment at \(s_1\).

The proof specializes the coefficients of the universal cut polynomial and its
open-cell evaluation point. It expands the resulting fibre polynomial as a
product and takes \(a\) out of every factor. The cut scalar ratio then gives
the displayed factors, since the cut \(j+1\) has shift
\((m_0+m_1)/2-(j+1)=h-j\). This is an algebraic consequence of
`DiscretePairUniversalSupportPolynomial` and `DiscretePairGeometricScalarRatio`.
