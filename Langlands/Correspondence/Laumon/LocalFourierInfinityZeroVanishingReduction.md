# Reduction of infinity-to-zero vanishing to the finite chart

`localFourierInfinityZeroVanishingReduction` proves
`LocalFourierInfinityZeroVanishingReductionStatement`. It deduces both
clauses of `LocalFourierInfinityZeroVanishingStatement` from
`FourierFiniteCycleRankStatement` and
`LocalFourierInfinityZeroStalkComparisonStatement`.

The stalk comparison premise expresses the stalk consequence of Laumon's
Lemme (2.4.2.1)(ii), printed p. 162, for the perverse representative
\(K=j_!F[1]\). Given an isomorphism between the pullback of \(F\) to the
punctured trait at infinity and a lisse sheaf \(V\), it identifies degree
\(-1\) of the global stalk at \((\infty,0')\) with the unshifted
degree-one local stalk of \(V\). The shift \([2]\) in Laumon's comparison
accounts for the degree change. The local stalk is the one in
Définition (2.4.2.3), printed p. 163.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

For either direction, the proof chooses \(F\) by
`exists_lisse_upperStar_puncturedEndToGm`. It maps the restriction
isomorphism through field monodromy and then through restriction along
`completionRestriction k`. This identifies the slope support of the
completed monodromy at infinity with the slope support of \(V\).
The bound \([1,\infty)\) makes this support disjoint from \([0,1)\).
`isZero_finiteFourierOriginChartStalk_zeroExtendedShift` gives vanishing
of the global stalk using Corollaire (2.3.2.3)(ii), printed p. 160.
The stalk comparison transports the vanishing to the local module,
as in (2.5.4), printed p. 167. The exchanged direction uses the same
proof because the published definitions use the same punctured end
and the same kernel in source–target coordinates.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)
