# Homogeneous Chevalley restriction for reductive Lie algebras

`chevalleyRestriction` proves `ChevalleyRestrictionStatement`. Its proof uses
root charts and homogeneity to extend a Weyl-invariant polynomial on the
Cartan. The argument works over an algebraically closed field of
characteristic zero and includes the center of the reductive Lie algebra.

A nondegenerate invariant form identifies the symmetric algebra with
polynomial functions. The Cartan is orthogonal to the nonzero root spaces.
For opposite root vectors \(e,f\) with \([e,f]=h\), invariance gives
\(B(h,y)=\alpha(y)B(e,f)\) on the Cartan. This matches the reflection on
Cartan vectors with the dual reflection in the hypothesis, so the Cartan
polynomial satisfies the reflection identity in each opposite-root chart.

The generic power-series chart gives an invariant extension after inverting
the root factors. `Data.exists_homogeneousPolynomial` removes these
denominators with the opposite-root charts and recovers a polynomial of the
prescribed degree. `Data.adjointDerivation_eq_zero` and
`Data.eval_eq_on_cartan` give infinitesimal invariance and equality on Cartan
vectors. The symmetric-algebra coordinate equivalence transfers invariance
and homogeneity back to the symmetric algebra. Evaluation on the Cartan
detects equality because the restricted bilinear form is nondegenerate and
the field is infinite.

Knapp, *Representation Theory of Semisimple Groups* (1986), pp. 221–223,
describes the Harish-Chandra homomorphism. The homogeneous extension proved
here supplies the symmetric-algebra surjectivity used in its filtered
construction.
