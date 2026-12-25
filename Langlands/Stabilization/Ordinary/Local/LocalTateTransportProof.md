# Transport of the subgroup conditions

`Langlands.Stabilization.Ordinary.Local.localTateTransport` proves
`LocalTateTransportStatement` for the group identification in the norm
argument for Arthur, *A stable trace formula III*, §8, pp. 121–122.

The proof uses `groupCohomology.mapIso` with the group isomorphism defined
by $d$ and the inverse coefficient isomorphism. The inverse of the resulting
cohomology isomorphism is the map with group component $d$ and coefficient
component $q$. Its bijectivity in degree two transports existence and
uniqueness from `InvariantFamily.fundamentalClasses_of_relativeImages`.

For a subgroup $P$ of the local Galois group, give its fixed field the
induced $\mathbb Q_p$-algebra structure. Its relative Galois subgroup is
$P$ by Galois correspondence. The proof uses
`InvariantFamily.relativeClassFormation_subgroupConditions` over this
field. The first cohomology is trivial, the second has cardinality $|P|$,
and the restricted local class generates the latter.

For each $S\le G$ take $P=d^{-1}(S)$. Restriction of $d$ gives a bijection
$P\to S$. The proof transports cohomology along this bijection and the
restriction of $q$, which is bijective in every degree by the first step.
In degree one this gives the vanishing of $H^1(S,M)$. In degree two the
composition law `groupCohomology.map_comp` shows that the restricted common
class maps to the restricted local class. Injectivity transfers generation
by integer multiples. The restricted common class therefore generates
$H^2(S,M)$, which is in bijection with the group of order $|P|$, so its
additive order is $|P|=|S|$.
