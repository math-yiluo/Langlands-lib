# Counting the absolute roots over a multipliable relative root

`multipliableRelativeRootMultiplicity` proves `MultipliableRelativeRootMultiplicityStatement` over an arbitrary field. The rank-one unitary model in Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, §2.7 and Fact 2.7.1, pp. 108–110, and the restriction of scalars in the proof of Proposition 7.1.1, p. 239, motivate the ratio. The proof computes the dimensions by restriction of absolute roots.

The inclusion of the maximal split torus \(S\) factors through the maximal torus \(T\) representing its centralizer. Since \(2a\) is a root and no positive integral multiple of a root of order at least three is a root, \(a\) is indivisible. A generic cocharacter can therefore be chosen for which \(a\) is simple.

Pass to a finite Galois extension splitting \(T\). Scalar extension preserves the dimension of each \(S\)-weight space. For a nonzero weight, `finrank_restrictedWeight_eq_ncard` writes the extended space as the sum of the absolute root spaces with that restriction. These spaces are independent by the split torus weight decomposition. Each is a line by `splitRootLieLine`, so their number gives the dimension.

The simple roots above \(a\) form partner pairs. Choose one member of each pair and let \(n\) count the chosen members. The injective upper enumeration in `SimpleRootFiber` lists three roots per pair over the positive integral multiples of \(a\). The enumeration by sums lists one per pair over the positive integral multiples of \(2a\). Only \(a\) and \(2a\) occur on the first list, and only \(2a\) on the second. `pairedFiberCount` subtracts the second count from the first using disjointness of the two fibres. Thus the respective dimensions are \(2n\) and \(n\).
