# The polynomial Lie action evaluated at the origin

`ballLeviTangentAtOrigin X` keeps the two diagonal blocks of a matrix
`X` (the upper-left `r × r` block and the last diagonal entry) and puts
zero in both off-diagonal blocks. It is the derivative at the origin of
the Levi factor of the ball action along `X`.

The theorem `ballEvaluateOrigin_ballPolynomialLieAction` applies to the
weighted polynomial generators `ballPolynomialGenerator W p v` under the
following hypotheses: `F` is a nonzero finite-dimensional complex
inner-product space, `τ` is a regular Levi action on `F` that is
irreducible on the stabilizer, and the section weight satisfies
`W.toFun z = τ.toFun (ballLeviTrivialization z)` for all `z`. Stabilizer
irreducibility is used to identify evaluation at the origin with the
constant coefficient of a polynomial vector. Let `X = Y.matrices d` be
the Lie matrix of `Y` at the distinguished factor.

The theorem further takes a real-parameter curve `a` in the complex Levi
through the identity, whose entries have derivative at zero given by
`ballLeviTangentAtOrigin X` and whose inverse has entry derivatives
`ballLeviTangentAtOrigin (-X)`, and a vector `b` that is the derivative
at zero of `τ.toFun (a t) v`. Evaluation at the origin of the Lie action
of `Y` on the generator is then the sum of two terms:

* the directional derivative of `p` at zero in the direction of the
  negative upper-right column of `X`, times `v`;
* the value `p(0)` times `b`.

The derivative at the origin of the fractional action of the inverse
matrix is the negative of the upper-right column of `X`, which gives the
first term. The proof obtains the second term by comparing the
derivatives of the same regular coordinate polynomials in the entries of
the Levi matrix and its inverse.
