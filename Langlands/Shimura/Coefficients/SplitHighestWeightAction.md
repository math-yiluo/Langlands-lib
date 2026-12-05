# Highest weight actions in paired split charts

Let \(K\) be a characteristic-zero field and let \(A\) be a \(K\)-algebra with
involution. A split chart identifies \(A\) with the product of full
\(n \times n\) matrix algebras over \(K\) indexed by
\(I \times \{\mathrm{false},\mathrm{true}\}\), where \(I\) is finite. The action
`splitHighestWeightAction` projects a similitude point to the true factors and
applies the determinant-twisted polynomial highest weight representation from
`DeterminantTwist`.
`splitMatrixEquiv` extends the chart to each commutative \(K\)-algebra \(S\).
The formula on pure tensors gives its compatibility with maps of coefficient
algebras. Naturality of the twisted matrix action then gives an
`AlgebraicRepresentation`.

When the scalar map \(S \to S \otimes_K A\) is injective, the tangent point
over the dual numbers of \(S\) has projected factors \(1+\varepsilon Z_i\),
with \(Z_i\) the corresponding Lie algebra coordinates.
`splitHighestWeightAction_differential` evaluates the action on this point.
The square-zero expansion `hwTwist_one_add_smul` gives `hwTwistLie` after
extracting the coefficient of \(\varepsilon\).

Suppose the involution exchanges the two factors over each \(i\) by reversed
transpose. The central exchange construction lifts any invertible family
in the true factors to a point of multiplier one. Thus over every
characteristic-zero field extending \(K\), stable subspaces in the
split highest weight action are stable for the full product of general
linear groups. The polynomial model's irreducibility carries over to its
determinant twist and hence to the similitude action.

For regularity, the polynomial highest vector has exponents \(\kappa_i\)
in the true factors after twisting. The weight used in
`IsRegularHighestWeight` has those exponents on the true factors,
zero exponents on the false factors, and zero multiplier exponent.
Upper unitriangular points fix the same vector. The exponents in the
regularity condition are \(\kappa_i\) and \(-\kappa_i \circ \mathrm{rev}\)
in the two factors. Both are strictly decreasing when each \(\kappa_i\) is.
