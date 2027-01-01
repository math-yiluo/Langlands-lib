# Inverse contracting points for two charts

`TraceImage.Separation.contractingCharts` proves `ContractingCharts`.
For a source Levi chart \(Q\), it constructs another chart \(R\) with the
same Levi map and twisting origin, and a central point \(z\) of the Levi
such that \(z\) contracts for \(Q\) and \(z^{-1}\) contracts for \(R\).
The construction uses the geometry of the charts alone.

Choose the invariant central cocharacter defining the given parabolic
using `Q.L.exists_invariantCocharacter`. Factor it through the split
component of the Levi, writing \(c\) for the resulting cocharacter.
Negation amounts to precomposing with inversion on the multiplicative
group, so \(-c\) is also invariant. Its image in the ambient group has the
same centralizer as that of \(c\) by `Dynamic.centralizer_groupHom_neg`.
Thus `SchemeParabolic.exists_dynamic` applies with the original Levi map
and origin, giving a parabolic with the dynamic radical for \(-c\).

To obtain a measured chart, choose a semistandard compact subgroup and
pass to coordinates. The two Levi maps on points agree by the equality
of scheme inclusions. Hence the twisted coordinate maps also agree,
since both use the given origin. Apply `sourceChartNormalization` with
the compact subgroup's factorization. Evaluating the resulting equality
of twisted coordinate maps at the identity recovers the original
origin. The isomorphism of parabolics in the normalization identifies
the two radical images in the ambient group, so the dynamic radical
description still holds for \(R\).

Finally evaluate \(c\) on the chosen uniformizer of order one and map
the result into the Levi center to obtain \(z\). The radical of \(Q\)
has the required image by the dynamic description of its defining
cocharacter. Evaluation of \(-c\) on that same uniformizer gives the
inverse point by the homomorphism property of the lattice section.
This supplies the second contracting point with the required sign.
