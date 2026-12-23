# Tensor products of terminal quotients

In `Langlands.Aubert.CutComplex`, a `SplitOrder` presents an ordered index set
as the concatenation of two others. Its `join` puts a pair of finite subsets
into the combined index. The equivalence `indices` partitions a subset back
into its two pieces and `edges` partitions the possible insertions.

`Diagram.TensorComparison A B C` equips three cut diagrams with such an order
and linear equivalences from the tensors of the two terms to the combined
terms. These equivalences commute with the structure maps on pure tensors.
The starting point for this construction is the tensor differential of two
signed cut complexes, with a presentation of each quotient as in
`TerminalPresentation`.

For terminal presentations of the two factors in degrees $i,j$ and the combined
diagram in degree $i+j$, `TensorComparison.exists_surjection` gives a surjection
from the combined quotient to the tensor product of the factor quotients. On
terms, `project` undoes the linear equivalence and tensors the two generator
maps. It vanishes outside degree $i+j$ since at least one generator map then
vanishes. Counting earlier indices shows that a left insertion keeps its sign
and a right insertion acquires $(-1)^{|s|}$ for left subset $s$. On pure tensors
the outgoing relation therefore splits into the two individual relations,
with this sign on the second. Additivity and the presentation's descent theorem
give the desired map. Expanding lifts of both factors in single summands puts
every pure tensor in its range, so it is onto.
