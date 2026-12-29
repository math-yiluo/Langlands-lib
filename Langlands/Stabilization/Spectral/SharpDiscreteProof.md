# Applying the sharp decomposition to the discrete trace

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
volume II, X.6.3, p. 1223, fix the infinitesimal character \(\nu\) and
sum over the spherical characters \(c\) outside the displayed places.
`sharpDiscrete` proves `SharpDiscreteStatement` for this sum at parameter
zero under the given realization and trace comparison hypotheses.

For a pure adelic representative \(g\) of a tensor \(f\),
`Sharp.DiscreteTests.sum_pure` extracts `Decomposed` from `Represents`.
By `Decomposed.isUnitOff` the test has units outside the level. Thus
`adelicUnitSum` applies to the semi-finite spectrum supplied by `Realizes`.
At fixed \(\nu\) it gives finite support in \(c\) on this test and a
`HasSum` with value `S.traceAt d ν g`. The other part of `Realizes`
identifies each summand with `P.value K V ν c g 0`. The assumed trace
comparison and `DiscreteTests.assembles` identify the sum with
`B.value f`. In particular, applying `HasSum.tsum_eq` to the chosen lift
proves `DiscreteTests.disc_eq`. This gives the same value for the chosen
lift as for every pure representative.

Adjoining all infinite places preserves both inclusions
\(\mathrm{ram}\subseteq V\subseteq U\). With `places U` large,
`sharpLevels` gives finiteness of the global character set at `places V`
and vanishing for a local tuple with no global extension there. Finiteness
passes through unchanged, and `disc_eq` transfers the vanishing to the
discrete trace. If `places V` is also large, apply `disc_eq` to each
projected tensor in the decomposition and to both sides of the level
comparison. This gives the sum over global characters and invariance of
each term under insertion of projected units at the new places, as in
X.6.3, pp. 1224–1225, and X.8.1(5)–(6), p. 1242. The level comparison
allows any finite enlargement.
