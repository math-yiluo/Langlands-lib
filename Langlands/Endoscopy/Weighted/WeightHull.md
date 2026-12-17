# Comparing the two weights for fixed heights

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§2.2–2.3,
p. 123, uses a family with terms \(\exp(-i\Lambda(H_P))\) and the value
at zero of its chamber sum. Halleck-Dubé, *The weighted fundamental lemma
for non-split groups*, §16.1, p. 150, just before Remark 16.2, uses the
volume of the convex hull of the projections of the negative local heights.
`WeightHullStatement` formulates the mathematical comparison for **the same**
heights and Euclidean structure. It does not identify the two choices of
local height. With \(|\varpi|=q^{-1}\), logarithmic heights scale the
valuation heights of p. 150 by \(\log q\). `WeightTransportStatement`
addresses changes of scale and Haar measure separately.

Use a finite possibly nonreduced root set \(R\) and a Levi flat \(a\) in a
finite-dimensional real inner product space \(E\). Suppose the family
\(Y_P=-H_P\) is positive orthogonal in the sense of
`GMFamily.IsPositiveOrthogonalSet`. Across an adjacent pair of chambers,
the difference in this order is a nonnegative multiple of the simple root
vector of the first chamber pointing into it. Put
\(V=a\cap(\bigcap_{\alpha\in R}\ker\alpha)^\perp\). The assertion is
\[
  \lim_{\Lambda\to0\ {\rm regular}}
     \sum_P \frac{\exp(i\Lambda(Y_P))}{\theta_P(i\Lambda)}
    = \operatorname{vol}_V
       \operatorname{conv}\{\operatorname{pr}_V Y_P:P\in\mathcal P(a)\}.
\]
`twistedWeight` takes the limit on the set where every denominator is
nonzero. `projectedWeight` applies `arthurWeight` with Euclidean volume
on \(V\). It uses the dimension of \(V\) even for coincident vertices or
a hull of smaller affine dimension. On the left, `GMFamily.theta` uses the
Gram volume in the same inner product.

The comparison is the polytope integral formula for a positive orthogonal
set evaluated at zero. The simple root directions enter the chamber term
through the volume and linear factors of the cone at \(Y_P\). Projection
removes a common central coordinate, which contributes a phase tending to
one. The statement includes the weak inequalities in positivity, so a
comparison via simple polytopes must also handle degenerations. This file
states the comparison without proving it.
