# Comparison by reconstruction of points

For a perfect field $k$ of characteristic $p$, `seriesEvaluations` gives the
family of evaluations of primitive Witt covectors associated with linear
functionals to the field covectors. Assuming affine point reconstruction for
finite commutative groups of $p$-power exponent, `seriesComparison` gives a
natural injective Witt-linear map from these functionals to the primitive
covectors of the Cartier dual, respecting both operators. This implements the
series method of Fontaine, *Groupes p-divisibles sur les corps locaux*, Chapter
III §5.2, pp. 155–157, using affine reconstruction as an explicit hypothesis.

The exponent bound on the group kills its module by additivity of pullback.
The series evaluation therefore applies. Its operator and scaling laws, zero
detection, additivity and naturality furnish `ComparisonEvaluations`.

To verify the required norm condition, take an algebraic closure of $k$.
For each allowed exponent outside the sequence $1/p^i$ in the positive
truncation range, choose root systems fixing that exponent whose Teichmüller
representatives sum to zero at every depth. Apply their weighted extensions to
the reconstructed point. Evaluating a primitive covector at the product gives
the sum of the evaluations, zero by `seriesEval_norm`. Uniqueness in affine
reconstruction over the extended series ring identifies the product with the
identity point. The coefficient formula for weighted extension gives the
remaining weight conditions. Thus `ComparisonEvaluations.points` and
`ComparisonPoints.hasInjectiveComparison` supply the claimed comparison.
