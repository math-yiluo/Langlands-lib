# Integral twists and the average over a compact matching family

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, p. 153, formula (2), averages the matching contributions over surviving twists. This module uses the original row's transfer factors and integrals. It needs the row realization of a compact matching family and uses its original rational Lie representatives throughout.

`Family.Good` indexes the surviving twists. `Above` is the fibre of pairs over a twist, which may be empty. For a numbering of the surviving twists, `numbered` identifies the dependent sum of these fibres with the subtype `Retained` of the full pair set.

If a twist survives, the representative was chosen to put its torsion point in the unit. `Row.integral_rows` applies `IntegralTwistFamily.of_reps` to the second projections of the fibres. Their images are precisely the chosen Lie representatives and each projection is injective on its fibre. This gives the original twists, vectors and products together with the integral torsion points and ambient Jordan decompositions. Uniqueness of the rational labels identifies the labels before and after restriction.

`average_retained` uses the surviving class fibre sum and reindexes by `numbered`. When the surviving set is empty, the row misses the unit everywhere. The off-unit kernel property gives zero for every original integral, proving the equality with the empty sum under the convention \(0^{-1}=0\). `summand_zero` uses the same kernel property for a discarded pair by transporting any unit hit along the rational conjugator from its label. Consequently `average` may sum over every pair with the same denominator. Both sums require finite enumerations of the indicated types, available from `Row.finite_pairs` under the Levi bound.
