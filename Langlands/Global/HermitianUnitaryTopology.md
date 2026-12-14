# Topology on isometries of Hermitian triples

For an algebra $D$ over a commutative topological ring $R$, `frameUnitaryGL`
sends a triple isometry to the corresponding unit in the endomorphism ring of
$D^3$. The topology on `frameUnitary` is induced along this homomorphism, with
the module topology on the endomorphism ring and the usual units topology
recording both a map and its inverse. The topology and Borel measurable space
are scoped to `Langlands.Global.WeilSiegel`.

For $D$ finite free over $R$, the endomorphism ring is itself finite free.
Its multiplication is continuous by `IsModuleTopology.isTopologicalRing`,
so this construction gives a topological group. With the module topology on
$D$, evaluation at any fixed triple is continuous by linearity in the
endomorphism. Inverse evaluation follows by composition with inversion.

For Hausdorff $R$, `isClosedEmbedding_frameUnitaryGL` describes the range by
intersecting the closed conditions that each pair of triples retain its value
under `framePairLinear`. The pairing is continuous by continuity of bilinear
maps with finite first argument in the module topology. Finite free coordinates
and the units embedding into the product with the opposite ring then give
Hausdorffness, second countability and local compactness under the respective
hypotheses on $R$, including Hausdorffness for local compactness. This is an
internal application of the module topology to the pairing-preserving subgroup.
