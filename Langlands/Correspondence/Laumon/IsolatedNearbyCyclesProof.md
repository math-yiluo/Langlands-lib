# Laumon's splitting of the nearby stalk at an isolated support point

The theorem `Langlands.Henniart.Laumon.isolatedNearbyCyclesSummand` proves
`IsolatedNearbyCyclesSummandStatement` in universe `u`. For the stated separated
finite-type strict charts and a compactification of `h` with `h` proper on the generic
fibre, it proves that the following two maps are isomorphisms at every bounded
constructible `ℚ̄_ℓ`-complex `K` on the source chart.

- `compactifiedProperExchange` compares the nearby cycles of the proper direct image
  of `j_! K` with the proper direct image of its nearby cycles.
- `compactifiedNearbyComparison` compares the nearby cycles of the proper direct image
  of `j_! K` with the nearby cycles of `Rh_* K`.

It also proves that `isolatedNearbyStalkRestriction` is a split epimorphism at
every geometric point over a closed point satisfying the stated isolation condition.
The comparison identifies its domain with the corresponding nearby stalk of `Rh_* K`.
The hypotheses and maps are given in [the statement](IsolatedNearbyCycles.md).

The Lean proof applies `isolatedNearbyCyclesSummandReduction` to the theorems
`vanishingCyclesAdicProperExchange`, `strictNearbyCyclesBoundedConstructible`
and `isolatedSupportCounitSplit`. The first gives proper exchange for the
bounded constructible extension by zero on the compactification. The comparison
with the direct image uses that the open immersion of generic fibres is also
closed. The second gives bounded constructibility of the nearby cycles of the
extension. The third uses proper base change and isolation of the support to
split the proper adjunction counit at the image of the geometric point in the
special fibre of the compactification. The exchange along the open immersion
then identifies the resulting summand with the source nearby stalk.
[Proof of the reduction](IsolatedNearbyCyclesSummandReduction.md)

Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et
conjecture de Weil* (1987), Lemme (2.5.3.2), printed p. 167, states the splitting.
Deligne, SGA 7 II, Exposé XIII, (2.1.7.1) and (2.1.7.2), printed p. 101, gives
the proper and smooth exchange formulas for torsion coefficients as in (2.1.1),
printed p. 98. The Lean proof uses their adic proper-exchange and open-immersion
counterparts.
