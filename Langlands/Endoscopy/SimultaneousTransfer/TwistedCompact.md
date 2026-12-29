# Twisted conjugation near a fixed point

This is an internal reduction of uniform compactness for regular orbital
integrals to [matrix interpolation](MatrixRoot.md). The application is
to the twisted orbital integrals entering the matching sums in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.2.4 pp. 34–35 and I.4.11 pp. 95–96
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).

Let $G$ be a locally compact topological group and $\sigma$ a continuous
endomorphism. Suppose $R:G\to\mathrm{GL}_n(K)$ is a homomorphism and
a closed embedding, where $K$ is a Hausdorff topological field of
characteristic zero. `DiagonalPower` supplies a positive integer $m$ and
a matrix $S$ satisfying $R(\sigma^m x)=S R(x) S^{-1}$. It requires $S$,
$S^{-1}$ and the images of the fixed points to be diagonal.

`DiagonalPower.compact` bounds $x^{-1}\sigma(x)$ in a common compact set
whenever $z$ is fixed by $\sigma$, sufficiently close to one, and
$w=x^{-1}z\sigma(x)$ lies in a prescribed compact set. Indeed,
`iterateProduct` multiplies $w,\sigma(w),\ldots,\sigma^{m-1}(w)$ in that
order. Cancellation gives $x^{-1} z^m \sigma^m(x)$, hence

$$R(\operatorname{iterateProduct}(w,m)) S =
 R(x)^{-1} (R(z)^m S) R(x).$$

The left side ranges in a compact set by continuity. Apply
`compact_conj_power_mul` and pull the compact bound back under the closed
embedding to bound $x^{-1} z x$. Multiplying its inverse by $w$ proves
the assertion. `compact_translate` takes $\sigma(x)=p\theta(x)p^{-1}$
and $z=q p^{-1}$. It carries a compact bound on $x^{-1}q\theta(x)$
to one on $x^{-1}p\theta(x)$ for such $q$ near $p$ by translating
both compact sets on the right.
