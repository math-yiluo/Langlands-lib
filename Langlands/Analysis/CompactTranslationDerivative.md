# Differentiating translations in the supremum norm

For a compact topological group \(K\) and a real normed vector space \(V\),
`compactRightTranslate` and `compactLeftTranslate` pull functions in
\(C(K,V)\) back along right and left multiplication. Both translations
are jointly continuous in the group element and the function, using the
compact-open topology on continuous maps.

`hasDerivAt_of_compactPointwise` lifts pointwise one-variable derivatives
to a derivative in the supremum norm when the derivative family is
continuous in that norm. The proof uses `hasFDerivAt_compactFamily` with
the linear operator given by scalar multiplication of the pointwise
derivative. For translation along a continuous one-parameter subgroup,
the subgroup identity extends the pointwise derivatives at zero to all
times by translation. Their continuity in the supremum norm follows
from joint continuity of translation.

For right translation along the product of two curves through the
identity, the difference quotient splits into the first curve's
difference quotient plus the right translate of the second one's.
Joint continuity gives the sum of the two derivatives. Induction
extends the formula to a finite ordered product. These formulas are
the compact-continuous-function versions of pointwise differentiation
and the product rule.
