# The principal series before cohomological induction

`ParabolicPair.IsNormalizedInduction` identifies the Hilbert space isometrically with the Library space of normalized induction. The action extends left translation on the dense image of the smooth induced model. The latter uses equivariance by the inverse inducing action and the split character of exponent \(-(\nu+\rho)\).

`VoganUnitaryStage` places the original parabolic inside \(P^1\). Its regular element pairs against the original split Lie algebra by the trace form as \(-\operatorname{Re}\nu\). The inner pair lies in the realized zero Levi \(M^1\). Its split Lie algebra and nilradical are the intersections with the Lie algebra of \(M^1\), and its zero Levi maps to the original zero Levi by the subgroup inclusion. The two exponents are restrictions to the respective split Lie algebras. The representation on the original zero Levi is read on the inner zero Levi by inclusion.

`ParabolicPair.IsStagedInductionDecomposition` takes a parabolic pair, an inducing representation of its zero Levi and a split exponent. It requires the normalized induction to \(M^1\) at the purely imaginary inner exponent to be unitary. Its irreducible Hilbert summands have isometric intertwining inclusions with mutually orthogonal ranges whose sum is the whole space. The full unitary representation and its individual summands are then induced from \(P^1\) at the outer exponent. The full induction is equivalent to the original induction. The resulting Harish-Chandra modules of the individual inductions form a finite direct sum for the original Harish-Chandra module.

`VoganCharacterData.IsInducingPrincipalSeriesDecomposition` applies this relation to the minimal pair of the quasi-split real Levi furnished by `HasThetaStableData`. The associated fine character \(\delta\) acts on its one-dimensional space, and the associated negative exponent \(\nu\) gives the split action.

## Source

David A. Vogan, Jr., *Representations of Real Reductive Lie Groups*, Birkhäuser, 1981. Definition 4.1.11, printed pp. 143–144, gives normalized induction. Proposition 4.1.18, printed pp. 147–148, gives induction by stages. Definitions 4.2.1–4.2.2, printed pp. 149–151, give the parabolic for the negative real exponent and the unitary induction. Equations (4.2.7)–(4.2.8), printed p. 153, give the two direct sums. Definitions 6.5.1–6.5.2, printed pp. 392–393, give the inducing data. Theorem 6.5.10, printed pp. 402–403, uses the irreducible summands of the unitary induction in constructing the refined standard modules.

The Library source is `vogan-1981-representations-real-reductive` at SHA-256 `32dd344b307e26f05e45707df8470a223e9791da4ce1c76f0c26f829c447f55f`.
