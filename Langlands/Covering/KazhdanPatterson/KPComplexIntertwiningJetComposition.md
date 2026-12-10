# A length-additive step for complex intertwining jets

`HasKPComplexIntertwiningJetContinuation` fixes a real normed space of
right variables, a compact support and a finite jet order. The jet
depends holomorphically on the complex inducing parameters on the strip
of the permutation. On the convergence region, each jet evaluation is
the intertwining integral multiplied by its reciprocal gamma product.

`KPComplexIntertwiningJetStepStatement` treats a length-additive product
\(\tau v\) with \(\tau\) an adjacent swap. It starts with a continuation
for \(v\) of order \(3+q\) on the product of the angle and right-variable
supports. Its input family right translates the original sections by
the angular block and multiplies them by the signed angular phase and
a cutoff equal to one on the chart rectangle.

The proof applies `HasCompactTestJetCurry` to the shorter integral's
jets. This permits `kpComplexRightJetNormalization` to act on the angle
variable in operator norm after the change to the permuted root
parameter. On the convergence region, the shorter integral has the
permuted principal-series law and commutes with the right translations.
The rank-one operator then evaluates the chart integral. Twice the chart
measure gives the standard complex trace measure. Length-additive
composition and the root-product identity give the normalized integral
of \(\tau v\). These comparisons use the complex intertwining integral
of Kazhdan–Patterson, *Metaplectic forms* (1984), §I.6.
