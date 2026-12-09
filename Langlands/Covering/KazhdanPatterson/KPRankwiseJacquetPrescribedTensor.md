# Prescribed factors for a relative Jacquet tensor

`flattenedRankRep` reads a family on the blocks of each row of a refinement
as a family on the full flattened shape. Reading it back in the row
coordinates recovers the original representations. Irreducibility of the
individual factors passes to the flattened family.

`exists_genuineTensor_refinedJacquet_flattenedRankRep` assumes a genuine
source tensor, nonempty shapes with cochain-one comparisons, and
`KPTensorFactorsFor` for the determinant-twisted cocycle family. It takes
the rankwise Jacquet length formula and a genuine tensor presentation of
each row Jacquet module with prescribed irreducible factors. Each row has
length one, so the relative Jacquet module also has length one.
`exists_genuineTensor_refinedJacquet_of_rankwise` gives a tensor model with
factors in the corresponding weak classes. Changing representatives within
each weak class preserves the genuine tensor presentation, giving a model
with the prescribed flattened family.

The rankwise length and quotient comparisons come from Kaplan, Lapid and
Zou, *Classification of irreducible representations of metaplectic covers
of the general linear group over a non-archimedean local field*,
Proposition 5.1, p. 1068. The weak-class bijection in §4.2 before (4.8),
p. 1066, gives uniqueness of the weak classes. Weak equivalence preserves
the tensor presentation since the determinant twist in Definition 4.2,
p. 1063, is trivial on the determinant-power subgroup of the block.
