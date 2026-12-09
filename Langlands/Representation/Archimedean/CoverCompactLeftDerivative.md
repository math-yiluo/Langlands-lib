# Left differentiation on a compact covering subgroup

`coverCompactAdjoint` acts on the real compact Lie algebra through the
projection of the finite central cover. The compact Lie algebra is invariant
under this action, and `continuous_coverCompactAdjoint` proves continuity of
each orbit. The lifted exponential identifies conjugation of compact
one-parameter subgroups with this adjoint action.

For a continuous function on the compact covering subgroup, suppose the
pointwise right derivatives along an ordered real basis exist and are
continuous. At a point \(k\), differentiating left multiplication in direction
\(X\) gives the right derivative in direction \(\operatorname{Ad}(k^{-1})X\).
`coverCompactLeftDerivativeOfBasis` takes the corresponding combination of
basis derivatives. The coefficients are continuous functions of \(k\).
`hasDerivAt_coverCompactLeftTranslate_basis` uses the compact translation
criterion to obtain a derivative in the supremum norm. The sum of the
supremum norms of the coefficient functions bounds the operator from the
basis derivatives to the left derivative.
