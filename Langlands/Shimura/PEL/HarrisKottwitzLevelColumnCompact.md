# Compact-finite vectors of the real column

`AutomorphicTensorFactors.columnNormOneAction` assumes the closed real
column is invariant under the real norm-one group and restricts the
automorphic right action to that subspace. Under the Harris rank alternative
\(3 \le n\) or a second real place, `columnMap_compact` uses the joint
realization's compatibility with compact translation to intertwine the
archimedean tensor action on tensors with the chosen finite vector.

For `exists_columnCompactEquiv`, assume the Harris rank alternative and
that the pullback of the level to the infinite adeles is the transported
multiplier-one signature compact subgroup. Choose a nonzero finite vector
\(q\). Assume its closed column is invariant under the real norm-one group,
every vector in it is smooth for the finite adelic action, and its
intersection with the canonical finite submodule is the image of
\(u \mapsto u \otimes q\) under the joint realization.

The signature unitary stabilizer then maps onto the infinite compact
factor of the level, so the two orbit spans give the same criterion for
compact finiteness. Finite adelic smoothness gives membership in the
canonical finite submodule for compact-finite vectors in the column.
The intersection equality gives surjectivity, and contraction against a
functional with value one at \(q\) gives injectivity. The resulting
equivalence onto the compact-finite part intertwines the signature unitary
group and takes each archimedean vector to its original tensor column.

This identifies the compact part of the archimedean representation
underlying the spectral sum in Kottwitz (1992), proof of Lemma 4.2.
