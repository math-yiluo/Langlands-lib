# The omitted unit factors in ordinary transfer

Arthur, *The Endoscopic Classification of Representations*, §3.2, pp. 134–135, uses auxiliary transfer in (3.2.3) and extends a connected test by zero to the other components of the K-group. `HeckeOutsideUnitStatement` gives a criterion for the comparison of test functions in `HeckeLinkEvaluation`. It derives the normalization on omitted blocks from the two local descriptions of the level and the central character.

## The product outside the level

Fix transfer data $E$ for a setup $T$, an ordinary discrete system $D$ on the auxiliary group and a level $L$. The torus and character of $D$ must agree with the target torus and character, and $V=L.V$ must contain the exceptional set of $E$. At every finite place outside $V$, `SameLevel` asks that for each point of the away subgroup on the designated component, membership of its coordinate in the specified ordinary compact open be equivalent to membership of the localized point in the target compact open.

For $x$ on the central height domain of that component, write $u_p(x_p)$ for the evaluation of the target reference test at the localized point. Then for every sufficiently large finite set $J$ of blocks,

$$
\prod_{\substack{p\text{ finite},\ \mathrm{some}(p)\in J\\p\notin V}} u_p(x_p)
= \operatorname{outsideUnit}(L,x).
$$

Here the right hand side is the ordinary unit on the away part of $x$, with the restricted central character. The joint infinite block belongs to the level. The threshold for $J$ can depend on $x$.

`level_iff` reads the ordinary compact subgroup from its finite coordinates, since all coordinates in $V$ are already trivial on the away subgroup. If a local factor vanishes, `zero_factor` rules out membership in the product of that subgroup and the away centre. Indeed, `central_coordinate` realizes the central part locally and the local unit is nonzero on this product. In the other case choose a local central element $a$ carrying the point into the compact subgroup. `single_coordinate` embeds it adelically with every other coordinate trivial and identifies its ordinary character value with the local target character $\chi_p(a)$. By inverse central equivariance the original unit value is $\chi_p(a)$. The translated ordinary value is multiplied by $\chi_p(a)^{-1}$. Thus `remove_factor` extracts exactly one local unit value from the original ordinary value.

`product_away` applies this argument by induction on a set of blocks containing all outside places at which the point misses the compact open. When there are none, `awayUnit_mul` with central element one gives value one. Such a finite bound exists by `AdelicLevels.eventual`. The omitted coordinates of the away part equal those of $x$, giving `outside_target`.

## Projection on a link

For a link $P$, chart $B$ and component presentation $C$, `Aligned` requires the designated index, agreement of the composite of the two group isomorphisms with the identification of the designated component, and `SameLevel` transported to every target level of $P$. The link already supplies the group, torus, character and exceptional set comparisons. `inside_designated` proves agreement on retained blocks because restriction to the level followed by extension with identity coordinates preserves their local points. This applies to the whole infinite tuple together. The outside product and this block calculation give `Compatible` by `aligned_compatible`.

Consequently, for every link level and every target tensor at that level, reading its inclusion by $B$ and extending by $C$ gives exactly the ordinary projected tensor, including zero on the other components. This last equality uses `project_link` from `HeckeLinkEvaluation`. Existence of the chart and alignment of the compact opens are hypotheses.
