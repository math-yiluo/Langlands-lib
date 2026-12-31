# Regrouping the stable rows

`StableLabels.fibre` composes the two pushforwards of a finitely supported
function. Evaluation at the ambient class is the sum over its support
filtered by the composite label. Projection through the lift equivalence
is a bijection on the nonzero summands. This argument counts distinct
indices with the same label separately and does not require the whole
index type to be finite.

`ellipticTransfer` invokes `EllipticSupportStatement` at the radius
of an elliptic parameter or uses the supplied emptiness of proper
selections. It keeps the specified orbits and chooses one test for
each datum in the finite set, extending the family by zero. Coverage gives
matching on every active datum. For each row the fibre lemma expresses its
component as a sum over lifts. Inside that sum, substitute the given
coefficient and the local character identities, distribute the finite
product and combine the scalar product with the sign. The result is the
stable component required in `LocalPacket.EllipticAt`.
