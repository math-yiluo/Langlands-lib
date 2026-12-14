# Topology of a product chart over a local field

`SimilitudeProduct.localEquivalence` is the local-field version of the common multiplier comparison. It gives a continuous multiplicative equivalence under the stated topological ring hypotheses, finite-dimensionality of the source algebra, nontriviality of the product of multiplier rings and continuity of the scalar homomorphism. This supplies a topology argument for the local product comparison of Clozel §6.1, pp. 282–285.

For an injective ring map out of a finite-dimensional algebra, suppose its restriction to the scalar field is central and continuous. This gives a continuous scalar action on the target, making the map linear. The finite-dimensional closed embedding theorem applies over the complete normed field underlying the local field.

For the matrix equivalence centrality follows by surjectivity. Its restriction to scalars is continuous because each coordinate is a scalar matrix whose entries are either zero or the corresponding image in the coefficient product. The same embedding theorem applies to the diagonal scalar map itself since the target is commutative and nontrivial. The two embeddings give the group equivalence via `SimilitudeProduct.equivalence`.
