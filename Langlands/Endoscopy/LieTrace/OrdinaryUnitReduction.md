# The ordinary Lie algebra unit identity from Ngô's theorem

This module reduces the ordinary fundamental lemma for Lie algebras in
characteristic zero, Waldspurger, *L'endoscopie tordue n'est pas si tordue*,
§4.9 (p. 52) with the normalization of §4.7 (p. 51), to four inputs. Two are Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Théorème 1.11.1, in the form
`Langlands.Ngo.OrdinaryStatement` of [Ordinary](../../Ngo/Ordinary.md), and
weighted facet independence `WeightedFacetIndependenceStatement` of
[WeightedFacetIndependence](../Weighted/WeightedFacetIndependence.md). The other
two statements compare the objects of these results. The target
is `OrdinaryUnitStatement` of [OrdinaryUnit](OrdinaryUnit.md). Waldspurger's
theorem of §4.11 asks for this lemma in its hypothesis (e).

The route is the comparison of fields of Waldspurger, *Endoscopie et
changement de caractéristique*, applied here through `StandardDiagram.LocalData.of_laurent` of
[StandardLocalTransfer](../Weighted/StandardLocalTransfer.md). The identity of
local data over the Laurent series field $k((t))$ of the residue field $k$ of
$F$, at the integral regular parameters, gives the identity over $F$ at every
regular parameter. In the unweighted case the diagram is
`StandardDiagram.unweighted` of [UnweightedTransfer](../Weighted/UnweightedTransfer.md),
with a single endoscopic node and the full Levi subgroup, so no ellipticity of
the endoscopic datum is used. Its field transfer is
`StandardDiagram.LocalData.unweighted_of_laurent_univ` there.

## Definitions

Start with a based root datum `D`, a finite discrete group `Γ` and a based
action `ρG` on `D`. A [pointed datum](../Weighted/PointedRestriction.md)
`d` over this action determines all three actions used by the diagram.

* The ambient action `σ = ambientAction ρG` forgets the base.
* The common parameter uses `d.parameterAction` and the subsystem
  `d.rootSet` of roots whose coroots are killed by `d.κ`. The action includes
  the Weyl component of `d.θ`. Regularity is imposed for **all** ambient roots.
* The endoscopic action is `d.endoscopicAction` on `d.H`.
  The restriction `R = d.restriction` takes the orbit under the subsystem
  Weyl group to the orbit under the full Weyl group of `d.H`. The ambient
  map is forced to be `d.ambientImage` by `d.eq_ambientImage` and the
  projection property in the local data. In particular the ambient Weyl
  group may be larger than the group defining the common parameter.

The cocharacter function `χ = d.unitCharacter` evaluates the inverse of
`d.κ`. The `evaluates` field of `LocalData` compares this function with the
weights of the rational classes in every ordinary chart.

`StandardDiagram.LocalData.UnweightedAt X c` is the identity of local data
`X` for `StandardDiagram.unweighted σ Set.univ R` at the regular parameter `c`.
`LieSumData.unweightedValue` of the ambient family at `X.image c`, with the
character `X.character c`, equals `LieSumData.unweightedValue` of the
endoscopic family at `R.map c` with all coefficients one. Both values are sums
of [ordinary orbital integrals](../Weighted/UnweightedTransfer.md) of the
unit with their discriminant factors.

`StandardDiagram.UnweightedLaurentInput σ R π e es χ` asserts that over the
Laurent series field of the residue field of `F`, with unramified quotient
`(ComparisonFields.laurent π).other`, there are local data `Y` for the same diagram, frames and function
`χ`, with `Y.Good`, satisfying `Y.UnweightedAt c` at every integral regular
parameter `c`.

## The two comparison statements

`LieTrace.NgoUnweightedStatement` concerns a characteristic-zero local field
`F`, its residue field `k`, an unramified quotient `π` onto `Γ`, the pointed
datum above and a bound `n` on the absolute rank. Assume `WaldspurgerGood n`
for the residue characteristic and `GoodCharacteristic k D.base` in the
sense of [Ngô](../../Ngo/GoodCharacteristic.md). Given good local data `X`
over `F` for the indicated frames and character, the statement asks for
one good family `Y` over `k((t))` in the same diagram. Goodness here means
`LocalLieFamily.ComparisonData` at both nodes, including integrality,
standard measures, quasi-splitness of the Levi and the centralizer condition.

For each integral regular common parameter the statement asks for an
`OrdinaryPair P` on these Laurent models together with
[`P.MatchesSums`](../Weighted/UnweightedClasses.md) for the two families
at that parameter. It specifies equality of the underlying field types
and of the ambient based datum, and heterogeneous equality of the torus
point and both integral models, whose types depend on those data. The
comparison requires class bijections, the characters, measures and the
individual orbital integrals with the discriminant valuations of the
complementary resultant formula. It does not assume Ngô's identity.

`LieTrace.OrdinaryUnitRealizationStatement` has the hypotheses of
[the characteristic-zero unit statement](OrdinaryUnit.md) including
`C.PinnedDuality`, with a threshold `N` depending only on `n`. It asks for a
pointed datum of rank at most `n`, a finite discrete unramified quotient,
frames and good local data `X`. The two integral models must be the prescribed
ones, again using heterogeneous equality. The additional condition
`OrdinaryRows` requires finite transversals for each row `y`, a single
common regular parameter `c` and a positive real `z` at that row. For every
choice of transversals, `MatchesClasses` must identify the classes and
coefficients on both sides. In particular `X.character c` must correspond
to `D.Δ y` and each normalized diagram integral must be `z` times the
corresponding `Kernel.J`. The target coefficients are one.

The two realization statements are unproved here. In particular, proving
the agreement of the chart coefficients with the factor normalized as in
§4.7 and constructing the Kostant orbits and quotient measure comparisons
are additional geometric requirements.

## The reduction

`LieTrace.ordinaryUnit_bounds` uses `good_of_eventualBound` and
`PrescribedDiagrams.Realization.coxeterBound_le_rank` from
[RealizationBoundsProof](../Nonstandard/RealizationBoundsProof.md).
Writing `m = n! 4ⁿ`, the Coxeter bound is at most `4n²m + 1`. Since `m` is
positive, `eventualBound n = n + 1 + m + 12n²m` dominates twice the Coxeter
bound. A residue characteristic above it therefore passes both tests.

`LieTrace.ordinaryUnit_of_realization` takes the maximum of `eventualBound n`
and the threshold from the characteristic-zero realization. It obtains
`X` and the row comparisons, applies the bound just proved and obtains
`Y` and the ordinary pairs from `NgoUnweightedStatement`. Applying
`Langlands.Ngo.OrdinaryStatement` at each pair and
`OrdinaryPair.MatchesSums.unweighted` gives the integral Laurent input.
`StandardDiagram.LocalData.unweighted_of_laurent_univ` uses weighted facet
independence to transfer this identity to **every** regular parameter over
`F`, including nonintegral ones. Finally, at each row, `MatchesClasses.value_eq`
reindexes both sides. Simplifying the target coefficients and cancelling
`z` gives `OrdinaryMatches` for the specified tests and arbitrary transversals.
