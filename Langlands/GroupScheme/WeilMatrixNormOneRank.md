# Quasi-splitness and rank by Weil restriction

`Langlands.GroupScheme.weilMatrixNormOneRank` proves
`WeilMatrixNormOneRankStatement` for every finite separable extension $E/k$
and every positive matrix size $n$.

## Centralizers under restriction of scalars

For a cocharacter $\chi$ in an affine group $G$ locally of finite type over
$E$, write $\chi'$ for the transferred cocharacter in the Weil restriction.
`AffineWeil.isRepresentedBy_map_centralizer` shows that if $f:P\to G$
represents the dynamic centralizer of $\chi$ with $P$ affine and locally of
finite type, then its restriction represents the dynamic centralizer of
$\chi'$.

The dynamic centralizer consists of points with constant conjugation orbit.
By `testPointsEquiv_orbit`, a constant orbit over the extension gives a
constant orbit in the restriction. In the other direction, first consider a
test over $E$ regarded as a test over $k$. Pull the restricted orbit back
along `gmSplit` and apply the counit. The result is the original orbit by
`counit_testPointsEquiv_gmSplit_orbit`, and a constant orbit stays constant
by naturality. For standard affine tests over $k$, precomposition with the
unit and the counit identity give the reverse implication. This suffices on
the universal point of the corepresented centralizer, so `range_map_eq`
gives equality of the subgroup functors. The restricted map is monomorphic.

## Quasi-split groups and the matrix model

For a quasi-split group, `quasiSplitTorusCentralizerExistence` supplies a
maximal split torus with toral centralizer. Choose a cocharacter with the
same centralizer. The comparison above and the preservation of tori and of
connected reductivity under finite separable Weil restriction give a
cocharacter with toral centralizer in the restricted group. The criterion
`IsSplitTorus.isQuasiSplit_of_torusCentralizer` applied to the multiplicative
group proves `AffineWeil.isQuasiSplit_restriction`.

The dimension of $M_n(E)$ gives reduced degree $n$. The left tensor unit
provides the chart for `Splitting.groundIso`, identifying the norm-one group
with $\mathrm{SL}_n$. The split pinning in `SpecialLinear.FinSucc.exists_splitPinning`
supplies a split maximal torus. It is its own centralizer, so the same
criterion proves quasi-splitness over $E$. The restriction is therefore
quasi-split over $k$. Finally `affineWeilSplitRank` preserves the rank, which
`matrixNormOneSplitRank` computes as $n-1$.
