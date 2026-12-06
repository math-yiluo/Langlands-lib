# Convex-cover Čech exactness over the rationals

The ordered Čech complex of a convex open cover of a convex union in a
finite-dimensional real normed space is exact in positive degrees with
coefficients in any rational vector space \(W\). Its degree-zero cocycles
are the constant cochains. This is
`Langlands.Analysis.ConvexCoverCechRationalExactStatement`, proved by
`Langlands.Analysis.convexCoverCechExact_rat`.

The Čech differential is an alternating sum of evaluations, so additive
coefficient maps commute with it. Exactness for a product of coefficient
groups follows by choosing constants and primitives in each coordinate.
Exactness descends along a retraction of coefficient groups by applying the
retraction to each value of a constant cochain or primitive.

The proof applies `convexCoverCechExact` with coefficients in \(\mathbb R\).
A basis of \(W\) embeds it into a product of copies of \(\mathbb R\) by
viewing its rational coordinates as real numbers. This injection has a
rational-linear left inverse. The product and retraction arguments give
exactness for \(W\).
