# Proof of the compact type trace estimate

`weightedBlockTrace` proves `WeightedBlockTraceStatement` from the module
`Langlands.Stabilization.Local.WeightedReal.WeightedBlockTrace`. We use
the notation of that module and put \(a=r_i(1+\|v\|)\) and \(b=w_k\),
so that \(R=ab\) and \(a,b\ge1\). The argument is the usual comparison
with a summable majorant whose terms carry the required powers of \(a\).

## A single compact type

Expand the trace in an orthonormal basis \((e_j)\) of \(V_{ik}\):
\(\operatorname{tr}(WU)=\sum_j\langle e_j,WUe_j\rangle\). By
Cauchy–Schwarz and \(\|WU\|\le\|W\|\|U\|\), each diagonal entry has
absolute value at most \(\|W\|\|U\|\), and there are \(\dim V_{ik}\)
entries, so
\[
   |\operatorname{tr}(WU)|\le \dim V_{ik}\,\|W\|\,\|U\|.
\]
With the polynomial bounds on \(\dim V_{ik}\) and \(\|W_{ik}(v)\|\) this
gives \(|z_{ik}(v,f)|\le C^2(ab)^{2D}\|U_{ik}(v,f)\|\).

The same expansion writes \(z_{ik}(v,f)\) as a finite sum of inner
products of a fixed vector with \(W_{ik}(v)U_{ik}(v,f)e_j\). Evaluation
of continuous families of bounded operators and the inner product are
continuous, so \(v\mapsto z_{ik}(v,f)\) is continuous for fixed \(f\).
Linearity of the trace, of composition with \(W_{ik}(v)\) and of
\(U_{ik}(v,\cdot)\) makes \(f\mapsto z_{ik}(v,f)\) complex linear.

## Rapid decay of each term

Fix an order \(N\) and put \(n=2D+N+p\). Since \(a,b\ge1\), we have
\(a^Nb^p\le(ab)^{N+p}\). The seminorm hypothesis at order \(n\) gives
\[
   |z_{ik}(v,f)|\,a^N b^p\le C^2(ab)^{n}\|U_{ik}(v,f)\|\le C^2\alpha_n(f),
\]
that is,
\[
   |z_{ik}(v,f)|\,a^N\le d_k\,\alpha_n(f),\qquad d_k=C^2w_k^{-p}.
\]
The sequence \((d_k)\) is nonnegative and summable because
\(\sum_k w_k^{-p}\) converges. Neither \(d_k\) nor \(\alpha_n\)
depends on \(i\), \(v\) or \(f\).

## Absolute convergence

At \(N=0\) the last inequality reads
\(|z_{ik}(v,f)|\le d_k\,\alpha_{2D+p}(f)\). By comparison with the
summable sequence \(d_k\,\alpha_{2D+p}(f)\), the series
\(\sum_k z_{ik}(v,f)\) converges absolutely, and \(J_i(v,f)\) is defined
as its sum, so that \(\sum_k z_{ik}(v,f)=J_i(v,f)\) holds as a
convergent series. Since the series for \(f\) and \(g\) both converge,
\(J_i(v,f+g)=J_i(v,f)+J_i(v,g)\); complex scalars factor out of the sum.
Thus \(J_i(v,\cdot)\) is a linear form on \(T\).

## Uniform rapid bounds

For an order \(N\), sum the inequality of the previous section over
\(k\) and use \(a^N=r_i^N(1+\|v\|)^N\):
\[
   \Big(\sum_k|z_{ik}(v,f)|\Big)r_i^N(1+\|v\|)^N
     \le\Big(\sum_k d_k\Big)\alpha_n(f).
\]
By the triangle inequality \(|J_i(v,f)|\le\sum_k|z_{ik}(v,f)|\), so the
same right-hand side bounds \(|J_i(v,f)|r_i^N(1+\|v\|)^N\). The seminorm
\(\beta_N=(\sum_k d_k)\,\alpha_n\) is continuous as a nonnegative
constant multiple of a continuous seminorm, and it serves for all
\(i\), \(v\) and \(f\) at once.

## Continuity

In \(f\): at \(N=0\) the bound gives \(|J_i(v,f)|\le\beta_0(f)\). As
\(f\to0\), \(\beta_0(f)\to\beta_0(0)=0\), so the linear form
\(J_i(v,\cdot)\) is continuous at zero, hence continuous because \(T\)
is a topological additive group. This makes \(J_i(v,\cdot)\) an element
of the continuous dual \(T\to_{L}\mathbb C\).

In \(v\): each term \(z_{ik}(\cdot,f)\) is continuous, and
\(|z_{ik}(v,f)|\le d_k\,\alpha_{2D+p}(f)\) with a summable majorant
independent of \(v\). By the Weierstrass M-test (`continuous_tsum`), the
sum \(v\mapsto J_i(v,f)\) is continuous.

## Agreement with finite sums

If \(U_{ik}(v,f)=0\) for every \(k\notin s\), then for such \(k\) the
trace \(z_{ik}(v,f)=\operatorname{tr}(W_{ik}(v)\cdot0)\) vanishes, so
the sum \(J_i(v,f)\) equals the finite sum \(\sum_{k\in s}z_{ik}(v,f)\)
(`tsum_eq_sum`).
