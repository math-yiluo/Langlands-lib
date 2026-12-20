# The Lie comparison for a compact argument: proof

`Langlands.Endoscopy.Weighted.compactLieDescent` proves
[`CompactLieDescentStatement`](CompactLieDescent.md). It applies
`compactLieDescent_of_inputs` to two published theorems:
`CentralProjection.descentProjection`, the proof of
[`DescentProjectionStatement`](CentralProjection/DescentProjection.md), and
`inducedPairs`, the proof of [`InducedPairsStatement`](InducedPairs.md).
The statement page gives the source, Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §§6.2–3, with the coefficient convention of
the *Errata*, §1.

## The reduction

`compactLieDescent_of_inputs` derives the statement from
`DescentProjectionStatement.{0,0,t,0,0,0}` and
`InducedPairsStatement.{u,v,w,t}`, taken as hypotheses. Fix a geometric
valued field $E$, a model field $U$ whose base field `U.F` has
characteristic zero, a prime $p$ equal to the residue characteristic of
$E$, and data `P : CompactLieData U p` satisfying `P.standard` and
`P.nonstandard`. Write $I$ for
`barredDescentSum P.X.barred P.X.dI P.sI` and $J$ for
`epsilonDescentSum P.X.twisted P.X.Epsilon P.X.dJ P.C.Z P.sJ`, the two
sums of §6.2.

1. **The ordinary side is $I$.** `CompactLieData.ordinary_eq`, applied
   to `P.standard`, rewrites `P.ordinary` as $I$.
2. **The endoscopic side is $J$.** The fields of `P.innerValues` are
   `P.X.Epsilon`, `P.X.dJ`, `P.C.Z` and `P.sJ`, so
   `EpsilonValues.sum_eq`, which holds by definition, rewrites
   `endoscopicRegularSum P.X.twisted P.innerValues.value` as $J$.
3. **$I=J$.** `InducedPairsStatement` is applied to the diagram `P.X`,
   the center geometry `P.C`, the Levi spaces `P.spaces`, the local
   field `U.F` (a non-archimedean local field by the instances of
   `ModelField`, of characteristic zero by hypothesis), the quotient
   `P.π`, the induced pairs `P.pair`, the stable values `P.values` and
   the two unprojected systems `P.sI` and `P.sJ`. Its two evaluation
   hypotheses are the two components of `CompactLieData.projected`,
   applied to the primality of $p$ and the projection hypothesis at each
   common index $x$:
   $$
   s_I\big(e_I(x)\big)=S_2(x)\big(b_2(x)\big),\qquad
   s_J\big(e_J(x)\big)=S_1(x)\big(b_1(x)\big),
   $$
   where $S_1(x)$ and $S_2(x)$ are the first and second value functions
   of `P.values x`. Its paired regular identity at every common index is
   `P.nonstandard`. The last conclusion of `InducedPairsStatement` is
   $I=J$, which closes the goal.

The universe levels are those of the data: `CompactLieData.projected`
uses the projection statement at the levels `{0,0,t,0,0,0}`, and in
`InducedPairsStatement.{u,v,w,t}` the Euclidean space `P.V` has
universe `u`, the index type `P.Λ` of the barred Levis `v`, the epsilon
Levi types `P.X.Epsilon q` universe `w`, and the local field `U.F`
universe `t`.

## The theorem

`compactLieDescent` is `compactLieDescent_of_inputs` applied to
`CentralProjection.descentProjection` at the levels `{0,0,t,0,0,0}` and
to `inducedPairs` at the levels `{u,v,w,t}`. Its type is
`CompactLieDescentStatement.{t,u,v,w,a,b,i,j,k}`.
