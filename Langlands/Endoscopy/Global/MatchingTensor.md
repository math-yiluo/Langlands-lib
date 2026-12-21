# Matching on finite sets of places and adelic descent

Arthur, *A stable trace formula I. General expansions*, §4, pp. 61–62
(4.2)–(4.4), pp. 64–65 (4.9), uses products of the local factors for a
finite set of places and sums against orbital distributions. The retained
source is `arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`.
`Langlands.Endoscopy.Global.MatchingFamily` is the internal algebraic
passage from such local rows to finite and restricted tensor products in
fixed Haar coordinates. It uses [OrbitalTensor](OrbitalTensor.md) and
[local transfer descent](../SimultaneousTransfer/TransferDescent.md).
The argument works for arbitrary families of local `Matching` rows.
The normalization, central characters, strongly regular loci and
hyperspecial tests must be specified by the local realization.

For each place $v$ write $A_v$ for the source test space and $B_v$ for
the target test space. Write $R_{v,j}$ for `Matching.row`, the finite
linear combination of source orbital forms for a strongly regular row
$j$, and $S_{v,j}$ for the stable orbital form at that row. `MatchesLocal`
requires $S_{v,j}(g_v)=R_{v,j}(f_v)$ for every such $j$.

`MatchesAt` uses the tensor of the $S$ and the tensor of the $R$ as
linear functionals. By `matchesAt_tprod_iff` its elementary formula is

$$
  \prod_{v\in V} S_{v,j_v}(g_v)=\prod_{v\in V}R_{v,j_v}(f_v)
  \quad\text{for every tuple }(j_v)_{v\in V}.
$$

`matchesAt_tprod` multiplies local matches. No converse requiring
factorwise equality is imposed. `Matches` includes a finite match at
some $V\supseteq E$ with the prescribed reference tests elsewhere and
allows replacement of its target by any orbitally equivalent test.
`matches_includeAt` and `matches_pure` give both inclusions directly.
The definition makes sense before invoking any existence theorem.

## The induced linear map

The hypotheses `Inputs E` are local existence for every source test,
determination of the full stable class by strongly regular evaluations,
and matching of the reference tests outside $E$. From the first two,
`transferDescent` gives the unique linear `localMap` on orbital quotients.
`matchesLocal_iff` identifies its graph on tests by determination.
Consequently `localMap_unit` sends source reference classes to target
reference classes outside $E$.

`transferAt` tensors these local maps over $V$. The proof of
`matchesAt_iff` pulls the products of stable forms back through the
quotient projections and transfer. They give exactly the two linear
forms in `MatchesAt`. They separate the target tensor of stable classes
by `FiniteTensor.productFunctional_separates` and local determination.
Thus a finite pair matches exactly when the stable class of the target
is the transferred source class. `exists_at` lifts that class.

`transfer` uses the restricted tensor map with bound $E$. By the
elementary tensor formula and linearity it commutes with the finite
inclusions (`transfer_includeAtQ`). Hence a match has the predicted
stable class. Conversely, represent the source at one finite stage and
use `exists_at` there. The included target and any target of the
predicted class are orbitally equivalent by `OrbitalFamily.classOf_eq_iff`.
This proves `matches_iff`, identifying the relation on tests with the
graph of `onTests` after projecting the target. Surjectivity of the
projection gives `exists_match`. Equality of classes gives
`matches_iff_equivalent` and, by lifting source classes to tests,
`unique_transfer` for maps on the quotients.

## Independence of choices of finite sets

The finite maps commute with extension by reference classes, since the
new local maps preserve those classes (`transferAt_transition`). The
finite projections commute with extension as well, which proves
`matchesAt_transition`. If the target reference classes are nonzero
outside $E$, the inclusion of each stable stage is injective and
`matches_includeAt_iff` recovers the finite criterion at that stage.
Finally `localMap_eq` proves agreement of the quotient maps for two
admissible exceptional sets by testing on local regular rows. Reference
preservation is cofinite, so `transfer_eq_map` identifies the bounded
construction with the canonical restricted tensor map. Its naturality
gives `change_transfer`, the commuting square for arbitrary admissible
exceptional sets. None of these results requires a completion of the
algebraic tensor product.
