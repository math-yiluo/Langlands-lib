# Odd constituents of an orthogonal real Weil parameter

`Langlands.Endoscopy.Real.RealOddBlocksStatement` is a derived result for the stability question in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix E.1, pp. 195–196 (`agikms-2410-13504-v3-pdf`). It concerns a multiplicity-free decomposition `OrthogonalBlocks` of an orthogonal representation of the actual real Weil group on a space of dimension $2(m+1)$. The orthogonal type assumption applies to each summand separately. Irreducibility is algebraic over the complex numbers.

The statement separates two cases.

* Some dimension is odd if and only if there is a trivial line and a distinct sign line, all remaining blocks have dimension two, and the number of blocks is $m+2$.
* No dimension is odd if and only if all blocks are planes and there are $m+1$ of them.

`IsRealLine` uses the complex subgroup and the lift $j$ with $j^2=-1$ in that subgroup. Trivial action there together with the scalar $+1$ or $-1$ on $j$ determines the action on every element by `cases_complex_j`. Thus `HasRealLines` specifies the actual characters. The argument excludes repeated summands, in particular the stable split binary case of two equal characters.

## Results proved here

`RealWeil.exists_spanning_pair` takes an atom in the restriction to the complex subgroup. Such an atom exists by finite dimension. The irreducible representation on the atom has dimension one because the subgroup is commutative and the field is algebraically closed. For a generator $v$ the two normal forms for group elements and $zj=j\bar z$ place its entire orbit in the span of $v,jv$. The orbit spans by irreducibility. `RealWeil.irreducible_finrank_le_two` bounds the dimension by the cardinality of this generating set.

`isRealLine_of_odd` then has dimension one. On a generator the nondegenerate invariant pairing is nonzero, forcing every scalar to square to one. Every complex unit is a square, so the complex subgroup acts trivially. `IsRealLine.equiv` compares the actions with the same sign by the identity in their one-dimensional coordinates. `OrthogonalBlocks.real_dimension` calculates the sum of the dimensions by the given coordinate equivalence.

The two counting equivalences are stated here. They amount to combining distinctness with even total dimension, which rules out exactly one line. The conditional theorem `RealOddBlocksStatement.stable` combines the first equivalence with the stability criterion of `OrthogonalBlockCentralizerStatement`. No packet parametrization is used in the dimension argument.
