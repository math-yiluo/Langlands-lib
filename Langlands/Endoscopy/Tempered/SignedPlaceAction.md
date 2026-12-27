# Generic action from the matched Levi test

`Langlands.Endoscopy.Tempered.signedPlaceAction` proves
`SignedPlaceActionStatement`. The comparison uses the two equations in
AGIKMS, Theorem 1.8.1(1), p. 27 and the paired normalization discussed
in §1.10, p. 30, Lemma 6.3.1, pp. 106–107 and Appendix D.2, pp. 181–182.
All transfer, packet, realization and analytic hypotheses are those of
`TablePlace.SignedSource` and its respective branch.

## The residual identity and the test

`residualTempered` restricts the Arthur dimension condition to the
residual summand of the block multiset. Properness gives strict degree
descent by `ProperInduction.smaller`. For `ResidualComponent`,
`productIdentity` applies `leviProduct` with this smaller ECR2.
Multiplicity freeness gives equality of pairings at equal packet labels.

At split $O(0)$ the shift is the identity. `endpointProduct` takes
determinant compatibility from `leviEndpoint`. The proof then uses the
match directly. For each inducing class $c$, `leviSigned` gives a scalar
$z_c$ such that the paired extension at $w$ and the class of $s$ equals
$z_c$ times `U.levi w c` (`ScalarAt`). This comparison operator is
the signed general linear operator `U.signed w` tensored with the
identity on the residual representation. For this family of scalars,
`LeviProduct.factor`
expresses the paired trace at $(f,h)$ as the product of the signed
general linear trace `F.glTrace U w f` and the residual weighted trace
`weighted B p.residual z h`. For supported $h$, choose its matched sum
from `Matching.product`. At the general linear sample of the matching,
normalization gives the paired trace as the stable general linear value
times the matched sum of residual values, and comparison identifies the
signed general linear trace of the sample with that stable value.
Cancelling the nonzero stable value shows that the residual weighted
trace at $h$ equals the matched sum. Factorization now gives, for
every $f$, the paired trace as
the signed general linear trace at $f$ times the same matched sum.

`zeroComponent` observes that an occurrence would contribute a strictly
positive block dimension to a sum of zero. Every component element is
therefore zero. This gives membership in the determinant kernel and
the value one of every residual pairing at the endpoint. In the other
even orthogonal cases, `residualGeneric` takes the connected label and
the exterior conclusion from `signedResidualPacket`.

## Ordinary and exterior equations

For the ordinary equation, `shiftedFix` embeds each coordinate axis and
the residual subgroup into $A\times N_0$, checking the product character
by evaluation at the identity. In the residual component case, the
inducing functional conclusion follows from `signedTableAction` and the
product identity. In the endpoint case, `signedBlockLines` gives the
general linear lines, their normalization and involutivity of the
twists. For any inducing class choose a residual occurrence over it.
`signedLeviWhittaker` gives invariance of the inducing functional under
the shifted extension. In both cases `shift_sq` follows from the
component representative being the identity or an involution.

The proof of `ordinary` uses this information on the inducing space.
If the ambient functional space is trivial there
is nothing to check. Otherwise the ordinary datum supplies a nonzero
inducing functional and its Jacquet equation. `shiftedRealization` and
`ordinaryModel` transport the equality to every functional of the
given full induction.

For the exterior equation, `evenResidual` passes even orthogonal type
through `SameFamily`. The product line follows from the axes and
projections by `signedBlockLines`. The residual Arthur element vanishes
by temperedness. Together with the residual generic comparison, the
product identity, the heredity geometry and the exceptional Jacquet
equations, these give `P.OuterData` by `signedOuterData`.

## Assembly

`signedPlaceAction` introduces the place, the nonarchimedean structure on
its group and the signed source. Its first component is the ordinary
equation from `ordinary`, for every subgroup and character with ordinary
data. For the second component, given a nonarchimedean structure on
`P.H` and the exterior hypothesis, `exterior` gives `P.OuterData`.
