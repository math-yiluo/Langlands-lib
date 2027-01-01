# Haar factors for the two open cells

For a retained subset $I$ let $M_I,U_I,O_I$ be the literal Levi, standard
radical and opposite radical. The opposite group uses
`standardCocharacterForDuality` from `General.RationalFiniteLengthDuality`.
`IsCellWeightLevel` requires a compact open subgroup $L$ whose intersections
with $O_I,M_I,U_I$, in this order, multiply bijectively onto $L$. This is
`HasIwahoriIntersectionDecomposition` in
`BruhatTits.SpecialCompact.SmallSubgroupPredicates`.

Write $V(L)$ for `ambientCellVolume` and $D_I(L)$ for `cellVolumeProduct`.
With the default Borel Haar measures these are

$$
V(L)=\operatorname{vol}_G(L),\qquad
D_I(L)=\operatorname{vol}_{U_I}(L\cap U_I)
       \operatorname{vol}_{O_I}(L\cap O_I).
$$

`Langlands.Aubert.General.RationalPointFamily.RationalCellWeightsStatement`
asks for a function $h$ on all retained subsets satisfying
`HasBalancedCellWeights`. Every $h_I$ must be nonzero. If a torus
normalizer element conjugates $M_I$ to $M_J$ and $L\cap M_I$ to
$R\cap M_J$, for levels $L,R$ as above, then

$$
h_I D_I(L)V(R)=h_J D_J(R)V(L).
$$

This internal condition uses both denominators `oppositeCellVolume` from
`General.OppositeCellClasses`. They occur in `rationalOppositeCellUnit`
and `Connected.rationalStandardCellUnit` with the radicals interchanged.
The intended interpretation is that $V(L)/(h_I D_I(L))$ measures the
Levi intersection with a normalization compatible with conjugation. The
statement records the resulting equation without choosing Levi measures.
