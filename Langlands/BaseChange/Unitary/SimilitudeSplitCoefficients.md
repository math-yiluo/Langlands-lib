# Split coefficient coordinates for unitary similitudes

`SimilitudeModel.SplitCoefficients` describes a ring equivalence from the
coefficient algebra to two copies of the scalar algebra. It carries the scalar
embedding to the diagonal and coefficient conjugation to the exchange of the
two factors. The preimage of \((1,0)\) is the idempotent selecting the first
factor.

The ring equivalence is a homeomorphism. For the first projection, multiply a
coefficient by the selected idempotent and add its conjugate. The result is the
scalar image of that projection. The closed embedding of scalars gives
continuity of the projection. The complementary idempotent gives the second
projection. The inverse sends two scalars to the sum of their scalar images
multiplied by the respective idempotents, so it too is continuous.

Over a field, the fixed-coefficient condition forces the component involution
to have a single orbit. Indeed, the indicator of an orbit is a fixed idempotent
and therefore comes from a scalar. Its value \(1\) on the orbit forces that
scalar to be \(1\), so every component lies in the orbit. A singleton orbit
makes the coefficient algebra a field by evaluation at its sole component. For
a two-element orbit, evaluation of scalars identifies the scalar field with
each component field. Surjectivity follows by placing an arbitrary entry in
just that component and adding its conjugate, which makes the result fixed
while preserving the prescribed entry. The two evaluation maps then yield the
split coordinates, with the exchange law following from the fixedness of
scalars. Conversely, the idempotent \((1,0)\) in the split product is nonzero
and has no multiplicative inverse.

`UnramifiedSimilitudeDatum.IsSplit` asks for the existence of these coordinates
on the base coefficient algebra. `isSplit_iff_not_isField` identifies this
condition with the complement of `IsField` for that algebra. The argument
uses the fixed-coefficient condition directly and applies without a bound on
the coefficient dimension.
