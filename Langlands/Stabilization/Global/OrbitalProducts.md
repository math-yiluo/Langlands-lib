# Orbital products for localization

`OrbitalProductsStatement` connects two product formulas used in Arthur,
*The Endoscopic Classification of Representations*, §3.5, p. 161, in the
construction of $F_S$ before (3.5.9). For lifting, the restricted product
in `FamilyLifting` keeps all infinite places together. Localization in
`HeckeFamilyProduct` uses one orbital map per place of $S$. In both
conventions the maps take values on the same global regular indices for
the given datum.

Write $T$ for the finite places in $S$ and $U$ for the selected data.
`GroupsRows` requires the joint orbital map to evaluate on a pure product
as the product of the individual infinite evaluations. It also identifies
the finite maps at $T$. `Refines` requires this on both sides, the same
weight $w(j)$ at each regular index $j$, and agreement of the respective
unit maps outside $T$ with the ones used for lifting.

Assume `JointTensorStatement`, `HeckeFamilyProductStatement` in universes
zero and `PlaceTestsStatement`. The first conclusion concerns product data
whose source twist preserves the outside subgroup. Assume `InactiveAt`
(transfer vanishes off $U$ for all source tests of level $T$) and
`RestrictedFormulas`. The latter gives, for each selected datum, the
specified agreement, the restricted orbital product formulas on the same
levels and the unit fundamental lemma outside $T$. Then `Factors` holds
for the local products. In particular on either side the value at $j$ is

$$
w(j)\left(\prod_{v\in S} O_v(f_v)(j)\right)b(j),
\qquad b(j)=\prod_{p\notin T} O_p(1_p)(j),
$$

where $O$ denotes transfer or stable evaluation on the corresponding
side. The outside product is a `HasProd` over finite subsets. Its factors
retain the original unit normalizations. The tests use the inverse
central character in `outsideValue`.

The second conclusion supplies `InactiveAt` for the family of an
admissible Hecke system, with source levels `X.U.K`, whenever $T$
contains `X.V` and $U$ contains the active set at $T$. This deduction
uses only the level vanishing in admissibility. The restricted orbital
formulas, agreement of local maps and unit fundamental lemma remain
hypotheses for the respective groups.
