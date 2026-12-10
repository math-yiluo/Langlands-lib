# Evaluation in an étale frame after scalar extension

For a ring homomorphism \(R\to S\), a lift \(Q\to Y\) of an étale chart
determines a graph \(Q\to Y\times Q\).
`extendedAssociatedSectionEvaluation` evaluates a section of the tensor
extension in that frame using `constantAssociatedExtendScalarsComparison`.
The first lemma evaluates the
invariant-inclusion identity of
`constantAssociatedExtendScalarsComparison_unit_inclusion` at \(Q\).
Naturality along the graph identifies its composite with evaluation followed
by the tensor unit on the constant sheaf.

The second lemma allows an equivariant coefficient map out of the tensor
extension. Naturality of frame evaluation and of the constant scalar
restriction isomorphism moves this map to the constant sheaf. The identity
`constantScalarChange_unit` then identifies the result with the adjoint of
the coefficient map under extension and restriction of scalars on modules.
