# Simultaneous models of smooth proper schemes, abelian schemes, and their arrows

A `NumberFieldAbelianModel` specifies a smooth proper model over a ring of
integers with a finite set of places inverted, together with a model of an
abelian scheme over the original scheme. Its two identifications are on the
same generic fibre. Enlarging the exceptional set preserves those data by
base change, using the canonical comparison of successive pullbacks.

A finite family of such models can be put over one ring of integers by taking
the union of the finite sets furnished by `numberFieldAbelianModel`. For a
finite family of étale arrows between the original schemes,
`exists_numberFieldAbelianModelFamily_with_etaleArrows` then enlarges this set
using finite étale spreading. The arrows on the resulting models induce the
original arrows under the chosen generic identifications.
