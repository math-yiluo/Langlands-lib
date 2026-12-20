# Detecting matrix support by strict differentiation

`Langlands.Endoscopy.Tempered.exponentialSupport` proves
[`ExponentialSupportStatement`](ExponentialSupportStatement.md). Let \(F\)
be a complete nontrivially normed ultrametric field of characteristic zero.
We say an \(n\times n\) matrix over \(F\) is **supported on** a relation \(R\)
on the indices if its \((i,j)\)-entry vanishes whenever \(R(i,j)\) fails.
On one ball about zero, for every transitive \(R\),
\[
  \exp X-1\text{ is supported on }R
  \quad\Longleftrightarrow\quad X\text{ is supported on }R.
\]

## From the powers to the exponential

Use the entrywise sup norm. It is submultiplicative by
`Langlands.UltrametricMatrix.norm_mul_le`, and the matrix space is complete
as a finite product. The exponential series has positive radius by
`Langlands.HarmonicAnalysis.UnitConjugation.exponentialPositiveRadius`.

If \(X\) is supported on \(R\), every positive power of \(X\) is too.
Indeed, for \((i,j)\) outside \(R\), transitivity says that for each \(k\)
either \((i,k)\) or \((k,j)\) is outside \(R\). Induction on \(m\ge 1\)
therefore gives \((X^m)_{ik}X_{kj}=0\) for every summand of
\((X^{m+1})_{ij}\). Inside the convergence ball, remove the constant term
from the exponential series. This leaves a sum of scalar multiples of
positive powers, so no reflexivity of \(R\) is needed. Each coordinate
hyperplane \(Z_{ij}=0\) is closed. Passing to the limit proves that
\(\exp X-1\) is supported on \(R\).

## Recovering the support condition

The strict derivative of \(X\mapsto\exp X-1\) at zero is the identity.
Thus there is a ball about zero inside the convergence ball on which
\(u(X)=\exp X-1-X\) is Lipschitz with constant \(1/2\). Choose this ball
before fixing \(R\).

Suppose \(X\) belongs to the ball and \(\exp X-1\) is supported on \(R\).
Let \(Y\) agree with \(X\) on \(R\) and vanish elsewhere. Then
\(\|Y\|\le\|X\|\), so \(Y\) lies in the same ball. The first implication
shows that \(\exp Y-1\) is supported on \(R\). Outside \(R\) the difference
\(u(X)-u(Y)\) therefore equals \(-(X-Y)\) entrywise. On \(R\) the difference
\(X-Y\) vanishes. Taking sup norms gives
\[
  \|X-Y\|\le \|u(X)-u(Y)\|\le \tfrac12\|X-Y\|,
\]
so \(X=Y\), as required.

For an invertible \(g=\exp X\) on this ball, take \(R(i,j)\) to mean
\(i<j\). Vanishing of \(g-1\) on and below the diagonal says exactly that
\(g\) is upper unitriangular, and the criterion says this is equivalent to
\(X\) being strictly upper triangular. With \(R(i,j)\) given by \(i\ge j\),
only the entries above the diagonal are tested. There \(g-1\) agrees with
\(g\), so \(g\) is lower triangular exactly when \(X\) is lower triangular.

## Identities valid without a size bound

If \(X^k=0\), the rational series `NormedSpace.exp_eq_tsum_rat` vanishes
term by term from index \(k\) onward. The remaining sum is
`IsNilpotent.exp X` by `IsNilpotent.exp_eq_sum`. For any invertible \(g\),
conjugation by \(g\) is an \(F\)-algebra automorphism. Applying
`Langlands.HarmonicAnalysis.UnitConjugation.map_exp_sub_one` to this
automorphism and adding back the identity gives
\(\exp(gXg^{-1})=g(\exp X)g^{-1}\) for every \(X\).
