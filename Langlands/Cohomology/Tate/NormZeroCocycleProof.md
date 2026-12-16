# The tensor cocycle and the sign of its evaluation cup

`Langlands.Tate.normZeroCocycle` proves
[`NormZeroCocycleStatement`](NormZeroCocycle.md) over any commutative ring
\(R\). Let \(G\) be finite, let \(A,D\) be \(R\)-linear representations,
and take \(a\in Z^2(G,A)\) and \(x\in D\). The proof works directly with
Mathlib's inhomogeneous differential `groupCohomology.d₁₂`.

## The norm term

Write \(z(g)=\sum_t a(g,t)\otimes (gt)x\). In \(gz(h)-z(gh)+z(g)\),
the diagonal action gives the second tensor factor \((ght)x\) in the
first two sums. Replacing the index of \(z(g)\) by \(ht\) gives the
same factor in the third sum. By `mem_cocycles₂_def`, the combined first
factor is
\[
  g a(h,t)-a(gh,t)+a(g,ht)=a(g,h).
\]
Thus `normZeroCochain_mem` computes \(dz(g,h)=a(g,h)\otimes\sum_t(ght)x\).
Left translation by \(gh\) permutes \(G\), so the hypothesis
\(\sum_s sx=0\) makes this tensor zero.

## The evaluation term

For a dual cocycle \(b\), put \(w(y)=b(y^{-1})(x)\). Applying
`IsDualCocycle` to \(((gy)^{-1},g)\) gives the identity `dualWeight`
\[
  w(y)=b(g)((gy)x)+w(gy).
\]
This suggests the primitive used in `evaluation_primitive`,
\(k(g)=\sum_t w(gt)a(g,t)\). Reindex the last sum of
\(gk(h)-k(gh)+k(g)\) by \(t\mapsto ht\) and split the weight
\(w(ht)\) in the first sum using `dualWeight`. The resulting summand is
\[
 b(g)((ght)x)\,g a(h,t)
 + w(ght)\bigl(g a(h,t)-a(gh,t)+a(g,ht)\bigr).
\]
The first term sums to `evaluationCup` \(c(g,h)\), since `contractRight`
sends \(v\otimes u\) to \(b(g)(u)v\). The parentheses again equal
\(a(g,h)\). Translation followed by inversion permutes \(G\), so for
\(S=\sum_s b(s)(x)\) this gives \(dk=c+S a\).

Lean constructs the required two-cocycle as \(dk+(-S)a\), using
`d₁₂_apply_mem_cocycles₂` for the boundary. The calculation identifies
its underlying function with \(c\). By `H2π_eq_zero_iff` the class of
\(dk\) is zero. Linearity of `H2π` now gives \([c]=(-S)[a]\). This is the
negative sum in `dualSum`.
