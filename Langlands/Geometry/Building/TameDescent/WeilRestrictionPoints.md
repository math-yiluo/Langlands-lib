# Evaluation on points of a Weil restriction

Let \(G\) be an affine group of finite type over a finite field extension
\(l/k\) and let \(H=R_{l/k}(G)\). This module gives the point and conjugation
identities for the evaluation \(H_l\to G\) used in Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), §9.11, Proposition 9.11.1(1).

`weilEvaluation_affinePointMap` starts with a point of \(H(C)\) and a
\(k\)-algebra map from \(C\) to an \(l\)-algebra \(R\). It compares the
point obtained by passing to \(H_l(R)\) and evaluating with the point
obtained from \(G(l\otimes_k C)\) by the coefficient map
\(b\otimes c\mapsto b\,a(c)\). The proof applies the affine formula for
`AffineWeil.evaluation` and tensor naturality for `AffineWeil.pointsEquiv`.
`weilEvaluation_affinePointMap_of_tower` gives the same formula when the
target carries a specified \(k\)-algebra structure compatible with the
\(l\)-algebra structure. Compatibility identifies the specified structure
with restriction of scalars. Taking \(C=k\) uses the tensor-unit
isomorphism \(l\otimes_k k\simeq l\).

`weilEvaluation_rationalExtend` specializes this computation to \(R=l\).
Extending a ground-field point and applying evaluation gives the point
corresponding to it under `weilRationalPointsEquiv`. The comparison with
rational points uses the projection of the scheme pullback.
`weilEvaluation_innerIso` then applies functoriality of inner automorphisms
under base change and under the evaluation homomorphism.
