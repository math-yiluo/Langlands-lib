# Pointwise isometry families on \(L^p\)

Let \((X,\nu)\) be a measure space, \(\mathbb{k}\) a nontrivially normed field, and \(F\) a
normed \(\mathbb{k}\)-space. Suppose \(M(x)\) is a family of continuous linear endomorphisms
of \(F\) that is almost everywhere strongly measurable in the operator space. Suppose that
for almost every \(x\) the operator \(M(x)\) preserves the norm of every vector of \(F\).

For \(1\le p\le\infty\), `Langlands.isometryFamilyLp` is the linear isometry on `Lp F p ν`
given by the representative formula

\[
  \varphi\longmapsto \bigl(x\longmapsto M(x)\varphi(x)\bigr).
\]

`coeFn_isometryFamilyLp` gives this formula almost everywhere. The construction uses
almost-everywhere strong measurability of continuous linear evaluation in the operator
and vector arguments. Equality of the pointwise norms gives membership in \(L^p\) and
equality of \(L^p\) norms by `eLpNorm_congr_norm_ae`. Linearity follows from pointwise
linearity and the almost-everywhere description of addition and scalar multiplication
in `Lp`.
