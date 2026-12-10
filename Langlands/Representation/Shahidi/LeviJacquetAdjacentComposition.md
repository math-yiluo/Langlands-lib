# Jacquet pullback for moving the first factor past a pair

Let \(A,B,C\) be three representations of Whittaker type. Suppose the ordered products \(A(BC)\) and \((BC)A\) have stabilized Jacquet forms induced from the same Jacquet form on \(BC\). The construction `normalizedTwoBlockLeviJacquetFunctional` chooses a nonzero Jacquet form with the stabilized integral specified by its inducing forms and rectangular Haar measure. The theorem `leviJacquetSwapComposition_pullback_of_pairEquations` uses it on \(AB,BA,AC,CA\) and on their outer inductions. Two adjacent equations for arbitrary stabilized pair forms then give the composite equation through `leviJacquetSwapComposition_pullback`.

The maps `firstPairStagesOrderedMap` and `lastPairStagesOrderedMap` express the pair slots of the two kinds of adjacent map in the ordered products of the twisted representations. The map `firstPastPairStagesJacquetMap` uses the first adjacent map on \(ABC\) and the last adjacent map on \(BAC\). The rank identifications in the pair maps match those used in `leviJacquetSwapComposition`.

The construction is the composition of Jacquet functional equations in the multiplication argument of Shahidi, “On Certain L-Functions,” §3.2, and “Fourier transforms of intertwining operators and Plancherel measures for \(GL(n)\),” pp. 103–104. The pair and outer forms use Levi-stabilized Jacquet integrals.
