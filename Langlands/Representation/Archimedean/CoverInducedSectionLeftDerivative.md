# Left Lie differentiation of normalized sections

Conjugation converts the left derivative in direction \(X\) at \(g\) into
the right derivative in direction \(\operatorname{Ad}(p(g^{-1}))X\).
Expansion in a finite Lie algebra basis gives continuity of this derivative
for every right word of a normalized section.

The fundamental theorem of calculus expresses a right translation difference
as an interval integral of the right derivative. Differentiating this identity
in the left translation parameter gives the right derivative of the left
derivative. The continuous mixed derivative is bounded on each compact
parameter rectangle, which justifies the differentiation through the
interval integral. The resulting mixed derivatives give the right word
witness for the left-differentiated section. Differentiating the normalized
transformation law in the left variable proves covariance.

This defines `coverInducedSectionLeftDerivative`, the left Lie derivative
as a map on normalized smooth sections on the finite central cover.
The theorem `iteratedRightDerivative_coverInducedSectionLeftDerivative`
applies the same conjugated direction formula to each subsequent right word.
