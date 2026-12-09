# Weak factors of a relative Jacquet tensor

`HasKPRankwiseJacquetTensors` requires the normalized Jacquet module of each
source factor to satisfy `IsGenuineMetaplecticTensorProduct` for the
proposed refinement and its prescribed subblock factors. The tensor
predicate includes irreducibility of the block Jacquet module.

`exists_genuineTensor_refinedJacquet_of_rankwise` starts with a genuine
source tensor and assumes that the source shape, each block refinement and
the flattened shape are nonempty. The comparisons for these shapes must
have cochain identically one. The theorem assumes `KPTensorFactorsFor` for
the determinant-twisted cocycle family, the rankwise tensor condition,
irreducibility of each prescribed subblock factor, and length one of the
relative Jacquet module. It gives a genuine tensor presentation on the
flattening whose fine factors have the prescribed weak classes.

The proof applies the relative Jacquet quotient theorem to the identity of
the relative Jacquet module. The quotient theorem gives an irreducible
subquotient of each block Jacquet module with the appropriate tensor
factors. Each block Jacquet module is itself irreducible, so its
subquotient is isomorphic to it. Weak uniqueness of tensor factors identifies
the classes through the flattening equivalence of block indices.

The quotient comparison uses the normalized relative Jacquet compatibility
of Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean local
field*, Proposition 5.1, p. 1068. The weak-class bijection in §4.2 before
(4.8), p. 1066, gives the source for weak uniqueness of tensor factors.
