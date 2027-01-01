# The supplementary value and the transfer of a geometric lift

Arthur, *A stable trace formula III*, Proposition 3.1(a) and (b′),
pp. 29–30, prescribes values for two maps. This module compares the
ordinary defect of `ComparisonInputs` with the supplementary value
when the localized Levi datum occurs in that comparison family.
It uses the separation of the supplementary term in Arthur, *A stable
trace formula I*, §6, (6.1)–(6.3), as formalized in `LocalArthurIndividual`.

Let $\delta'$ be any stable geometric distribution on the auxiliary Levi,
including one supported at singular classes. Write $t\delta'$ for its
dual transfer and $p',p$ for the two character projections.
`SupplementaryDatum.RealizesAt.character_transfer` gives

$$
 \epsilon_{M'}(f,p'\delta') = -\epsilon_M(f,p(t\delta')).
$$

Here $f$ lies in `G.zeroTests T`. The hypotheses are `RealizesAt` for
the supplementary map with the projected inputs, inclusion of its target
in the specified full-character orbital space, `OrdinaryIntegrals.Evaluates`
for the ordinary map, and the matched individual data and equations.
The supplementary datum includes the global nonprincipal condition and
its localization. The sign comes from `LocalizedLevi.supplementary_eq`
and `individualDifference_eq`. Indeed the individual difference is the
invariant integral minus the individual ambient sum. Descent of the
comparison family identifies that sum with the endoscopic term of the
ordinary defect evaluated on $t\delta'$. The supplementary summand in
Arthur's first equation is separate from this sum.

## Proof on singular arguments

`AuxiliaryHeight.induction_fibre` decomposes a stable geometric distribution
additively over fibres of the class parameter. Finite support gives
membership in the sum of the local distribution spaces. Each summand
lies in the stable geometric space by finiteness of the semisimple orbits.

`AuxiliaryProjection.transfer_fibre` applies `geometricAt_map` to send
one such summand to the fibre over its norm. On an occupied source fibre
this gives an element of the corresponding `GermCentre.distributions`.
An empty fibre forces the transferred distribution to vanish. Additive
induction proves `transfer_geometric`, so `transferArgument` restricts
dual transfer to the ordinary argument space before character projection.

For `heightTransfer`, the two height evaluations on one summand use the
same compact input by `norm_height`. In the empty case both values are
zero. Additivity proves the identity for all stable geometric arguments.
The character formula follows by descending the supplementary evaluation,
using the two evaluations of the ordinary integrals and distributing the
height projection over their difference on geometric arguments.
The comparison concerns the two scalar values for each lift. It requires
no assertion that dual transfer itself descends through $p'$ to $p$.

The full character image in `RealizesAt.character_transfer` uses
`H.HeightComparison D`. The finite comparison here concerns the two
heights on the auxiliary extension. The matching of projected heights
with those on the source is separate.
