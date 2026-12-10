# Scalar extension of split similitude coefficients

`UnramifiedSimilitudeDatum.upperSplitCoefficients` extends split coordinates
on the base coefficient algebra to the upper coefficient algebra. If the
base coordinates identify \(m\) with \((m_1,m_2)\), the upper coordinates
identify the image of \(s\otimes m\) under `tensorCoordinates` with
\((\iota(m_1)s,\iota(m_2)s)\), where \(\iota\) is the extension's algebra
map. The construction tensors the base coordinate equivalence with the
identity, distributes the tensor product over the two factors, and contracts
each copy of the ground field.

The pure-tensor formula sends upper scalars to the diagonal. On pure
tensors, conjugation fixes the upper scalar and conjugates the base
coefficient, hence it exchanges the two coordinates. The generator acts
on the upper scalar and fixes the base coefficient, hence it acts by the
same generator on each coordinate. Both identities extend to all tensors by
additivity. Applying the formula with \(s=1\) shows that the coefficient
extension applies \(\iota\) to each coordinate.
