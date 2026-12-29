# Weighted Lie integrals under rational dilation

`NonstandardWeightedScaleStatement` isolates the change of variables in
the proper Levi terms of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, VI.5.7 (4) and (6), pp. 701 and 703. The
local comparison by perturbation is in vol. 1, III.6.7 (6)–(7),
pp. 390–391. The cancellation of logarithmic shifts for global rational
data appears in vol. 2, VI.1.14, especially p. 613. Here the shift is
the same scalar at every root and the logarithms are taken on the Lie
algebra.

Take a finite set \(V\) of places of a number field containing the
infinite places, and \(q\in\mathbf Q^\times\) a unit outside \(V\).
A `Perturbation.Term` supplies tuples \(X,N\) in the local Lie algebras
and the following expression at a scale \(c\).

* The coefficient is a fixed function of finitely many numbers
  \(\log\prod_{v\in V}|\alpha_v(cX_v)|_v\), where each \(\alpha_v\) is
  linear over the completion. For nonzero arguments these are the sums
  of the local logarithms.
* The discriminant factor is the product of the local half-discriminants
  at \(cX_v\). The orbit dimensions at \(X_v\) must agree across places.
* The integral uses a fixed measured space, weight and family of
  representatives \(g(z)\). Its integrand is the weight at \(z\) times
  the test function at \(\operatorname{Ad}(g(z)^{-1})(c(X+N))\).

`Term.value` multiplies these three factors. The statement compares
\(c=1\) on \(\phi\) with \(c=q\) on the pullback
\(Y\mapsto\phi(q^{-1}Y)\). It gives equality of the logarithm vectors,
the discriminant products, the integrands and the values. It also gives
equality of any two limits of corresponding finite sums along the same
nontrivial filter, as specified by `Perturbation.Limits`.

In the perturbation formula \(X\) represents the semisimple perturbation
and \(N\) the nilpotent part. These roles motivate the two arguments of
the expression. Their Jordan properties are unnecessary for the stated
identities. The identification of these coordinates with the weighted
integrals requires common quotient measures and weights, the same
coefficient function of the global logarithms and the two limiting
formulas. The statement does not establish those identifications or the
existence of the limits. It allows either sign of \(q\) without making
any claim about admissibility of a negative root function.
