# Proof of the initial branch reconstruction

`initialReconstruction` proves `InitialReconstructionStatement` under the stated Jacquet projection and local realization hypotheses.

First apply `initialMVW` to obtain the comparison of standard modules and `initialMoves` to get the singleton removal and the equality of positive and negative Jacquet multiplicities at dual labels. A nonzero map from the irreducible into a family member beginning with $-(i+1)$ is injective. Use `Front` to view it as an embedding with first entry `halfPoint b (2*i+3)`. Removing that entry supplies an irreducible with positive coefficient in the corresponding Jacquet column. This proves the leading condition for packing.

For the full exponent-zero operator the local GL presentations give the three maps of `initialTranspositions`. Use the given projected Jacquet quotient. At the packed end `initialZeroTail` with `initialOrdering` converts the data of `Word.packed` and the smaller opposite embedding into the family of ordered maps with zero common kernel. Here the smaller shape hypothesis of `InitialNested.At` supplies the required nested segments.

The actual multiplicities give the route of the word by `initialTower`. A length-one block puts the starting occurrence in the eligible family by `InitialCut.Line.present`. Evaluating its family degree bound at `InitialCut.point` and using group preservation supplies the bound for the dual label. Thus `InitialTower.Comparison.models` transfers the full models to the retained operators, including all the required powers at zero.

Apply `initialCut` to the full lines and `initialBounded` to the resulting packet data. These give the pair restrictions and the `InitialZero` formula for derivatives at exponent zero. For a reduced occurrence with $c \ge 2$ copies of $(b,1)$, put $k=\lfloor c/2\rfloor$. All lengths on the line are odd by hypothesis. The $k$th power of `T.jac b 1` gives a positive multiple of a single label after removing $2k$ copies, and the next power vanishes. The comparison at exponent zero uses the inverse Aubert permutation.

Use `JacquetTable.initialCriterion` and `first_zero_of_transfer` for the derivative criterion and absence on the other lines. The resulting hypotheses of `initialNested` prove the common endpoint assertion and remove the smaller shape hypothesis from packing. This supplies `InitialBranch.Inputs`. Finally apply `InitialTower.Comparison.commute` to the inverse permutation and invert the resulting comparison to recover commutation with $U$.
