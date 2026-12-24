# The split-plane sign with component temperedness

This construction concerns Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*,
arXiv:2410.13504v3, §7.6, proof of Lemma 7.6.1 and Lemma 7.6.2,
pp. 134–136, and the even predecessor of Theorem C.4.4(2).
`MixedPlane.ComponentTable` describes the two dualities, the ambient
Jacquet diagram, the labels and the coverage of standard modules on the
inner plane, and the enlarged derivative families. It uses
`MixedComponentSelect.FamilyInput`, whose ordinary temperedness condition
is restricted to the swap group and groups of degree above two.

## Restriction to the family

Assume that the chain has equal bottom and top lengths. Given the bounded
comparison, projection and component selection table theorems and the
corresponding system, `selectComponentBottom` constructs the selection
table result from the bottom segment in case (c). `ComponentExtension`
provides the ambient comparison, the plane character before restriction
and the bottom segments at the enlarged chains. `ComponentExtension.table`
uses the rank changes from the base to the plane and from the original
residual group to its ambient group to keep the relevant occurrences in
the family. The restricted operator therefore agrees with the original
one on the plane. For each plane occurrence, the scope and support
properties give coverage at its parameter. Equal endpoints on each
enlarged chain let the same selection theorem supply its derivative family.

## The marked sign

`ComponentTable.read` computes the inverse action on a smaller ambient
class by uniqueness of the group index and compatibility of the dualities.
`ComponentTable.same` assumes a selection and a marked summand, the ambient
negative embedding, the diagonal comparison and normalizations, and the
character, enlargement and tail calculations in case (c). It uses the
standard range, presentations, the one-dimensional GL block and good type
to recover a coordinate from the determinant of the erased flip. The
base has no blocks, so the parameter of the selected base occurrence is
empty. The ambient Jacquet laws transfer the signs to the enlarged chain.
The tail bound and the nonzero Jacquet word from the embedding imply a
nonzero induction coefficient at the resulting predecessor and ascent.
The empty base removes the old generator conditions, and length one makes
the lower derivative chain empty.

For each putative plane quotient, its own occurrence has the required
parameter of two added blocks. Coverage there gives an occurrence whose
standard module contains the ambient label. Positivity of the head and
distinctness of the quotients force the two occurrences to agree. Reading
the selected coordinate now gives the generator and completes the data
of `MixedPlane.Same`.
