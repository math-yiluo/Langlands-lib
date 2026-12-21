# Commutator directions in an exponential chart

`Langlands.Endoscopy.Tempered.exponentialDirection` proves
[`ExponentialDirectionStatement`](ExponentialDirectionStatement.md).
Let \(F\) be a nontrivially normed ultrametric field of characteristic zero
and \(i:Y\to A\) a linear topological embedding into a complete normed
\(F\)-algebra. The continuous monoid homomorphism \(\rho:G\to A\) and
the chart \(e\) at zero satisfy
\[
  i(g\cdot w)=\rho(g)i(w)\rho(g^{-1}),\qquad
  \rho(e(x))=\exp(i(x))\quad (x\in\operatorname{source}(e)).
\]
Given
\(i(u)=i(X)i(z)-i(z)i(X)\), we construct the sequence witnessing
[`OrbitDirection G p z u`](TangentAverageStatement.md).

## The sequence in the chart

Set \(t_h=p^{h+1}\) and \(k_h=e(t_h X)\). Since \(p\) is a unit and its
powers tend to zero, \(t_h\) tends to zero through nonzero scalars.
Thus \(t_h X\to 0\), so these arguments eventually lie in the open
source of \(e\). Continuity there gives \(k_h\to e(0)=1\). Put
\[
  d_h=t_h^{-1}\cdot(\rho(k_h)-1).
\]
On that tail the chart identity and linearity of \(i\) give
\[
  d_h=t_h^{-1}\cdot\big(\exp(t_h i(X))-1\big).
\]
By `Langlands.HarmonicAnalysis.UnitConjugation.exponentialPositiveRadius`,
zero lies inside the convergence ball. Hence Mathlib's
`hasDerivAt_exp_smul_const_of_mem_ball` gives the derivative \(i(X)\) of
\(s\mapsto\exp(s i(X))\) at zero. By `hasDerivAt_iff_tendsto_slope_zero`
the displayed difference quotients converge to \(i(X)\).

## The displacement and its joint limit

For \(K,L,W\in A\) with \(KL=1\) and any scalar \(a\), the private lemma
`displacement` gives
\[
  \big((a\cdot(K-1))W-W(a\cdot(K-1))\big)L
    =a\cdot(KWL-W).
\]
Indeed, the terms from the two copies of \(-1\) cancel, leaving
\(a\cdot(KWL-WKL)\). For \(K=\rho(k_h)\) and \(L=\rho(k_h^{-1})\)
we have \(KL=\rho(k_h k_h^{-1})=1\). Taking \(W=i(w)\) and
\(a=t_h^{-1}\) and using the action formula gives, for every \(h,w\),
\[
  i\big(t_h^{-1}\cdot(k_h\cdot w-w)\big)
    =\big(d_h i(w)-i(w)d_h\big)\rho(k_h^{-1}).
\]

On the product filter `atTop ×ˢ 𝓝 z`, the first projection gives both
\(d_h\to i(X)\) and \(\rho(k_h^{-1})\to 1\), the latter by continuity of
inversion in \(G\) and of \(\rho\). The second gives \(i(w)\to i(z)\).
Continuity of multiplication and subtraction in \(A\) therefore yields
\(i(X)i(z)-i(z)i(X)=i(u)\) as the limit of the right side. Since \(i\)
is a topological embedding, this proves
\[
  p^{-(h+1)}\cdot(k_h\cdot w-w)\longrightarrow u
  \qquad ((h,w)\to(\infty,z)),
\]
with \(w\) free to approach \(z\) independently of \(h\).
