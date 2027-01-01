# Tempered standard blocks and conjugate duality

`TemperedStandardBlocks L X` requires the Weil image of each \(X_\chi\)
for \(\chi\in\mathrm{standardWeights}(L)\) to have compact closure in
the general linear group. This includes the zero weight when it occurs.
There is no condition on the other entries of the family.

This is an internal sufficient condition for the conjugate-linear
equivalences used in `BlockPairs.reflected` and `UnitaryBlockPairs.reflected`.
Their separate hypothesis relating opposite nonzero standard weights by
duality or conjugate duality remains necessary for that argument.

## Operations on parameters

Inverse transpose is continuous, so duals preserve temperedness.
Applying `tensorL_tempered` to a block and the dual of a second block
gives the mixed case.

For an injective Weil intertwiner \(J:X\to Y\), choose a linear left
inverse \(P\). The map \(M\mapsto PMJ\) is continuous on matrices
and takes \(Y(w)\) to \(X(w)\). Applying the same identity at \(w^{-1}\)
controls the inverses, as in `MixedBlockShape.boundedOnWeil_of_continuous`.
Thus temperedness passes to \(X\). The signed square embeds in the tensor
square by `squareInclusion`, whose equivariance follows from `flatten_tensor`.

For the signed Asai representation \(T\), let \(C\) be the compact
closure of the Weil image over the quadratic extension. On the index
two subgroup, the two tensor factors come from a Weil element and its
conjugate by the chosen lift \(w\), transported by `nestedWeilEquiv`.
Consequently \(T\) takes that subgroup into the compact tensor image
\(D\) of \(C\times C\). The remaining coset maps into \(T(w)D\).
The union gives the required compact bound for either sign.

## From blocks to pairs

`ConjugatePairEquiv.induction` applies a conjugate-linear equivalence
pointwise to inducing sections. Equivariance on the subgroup gives
the covariance law for the new section. The norm character is fixed
by complex conjugation in `inducedDual`, so the equivalence intertwines
the norm-scaled monodromy as well. After restriction along the nested
Weil identification, `PairInduction.dualInduction` identifies induction
of the dual with the dual of induction.

`BlockPairs.conjugateDual` and `UnitaryBlockPairs.conjugateDual` lift
each nonzero restricted coroot to a difference of standard weights
using `exists_sub_of_mem_coroots`. Opposite restricted weights give a
signed square or signed Asai block. The other differences give mixed
blocks, with induction in the unitary case. In each case the tempered
parameter gives an equivalence with the dual of its Artin pair by
`ConjugatePairEquiv.artin_of_tempered`, allowing nonzero monodromy.
Transport back along the supplied block identification gives a
conjugate-linear equivalence from the given pair to its dual.
