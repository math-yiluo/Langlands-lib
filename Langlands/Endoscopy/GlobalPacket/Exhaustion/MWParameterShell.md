# The endoscopic pair sum for one global parameter

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. II, X.5.9 (1), p. 1218, and X.8.1, p. 1241, compare coefficients at
a fixed infinitesimal character and a fixed outside Hecke character.
`mwShellTerm` combines this indexing with the parameter readings of
`HeckeParameterSlice`. It is a derived summand for summation over the
product of the shell of radius $t(\psi)$ and all characters outside $V$.
Keep the endoscopic pair trace exactly when the outside character has an
ambient realization in the class $c(\psi)$. Otherwise use zero.

Fix `MWRecovery`, a comparison, a spectral expansion with its slice
identities, and a level containing the places of the Hecke stage.
`MWRecovery.shellTerm` identifies each summand on any matching family
with the trace of the corresponding part of the original coefficients
restricted to $\psi$. For a realizing family of the required class,
`Result.labels` restores the original part. Use the pair identity of
`MWRecovery.atLevel` and evaluate it by `adelicPairTrace`. In the other
case a nonzero restricted part would force a nonzero original part.
`HeckeTransferred.realized` and `HeckeTransferred.compatible` would then
give a compatible family. Its class differs from $c(\psi)$, so the same
label formula makes the restricted part zero.

For a level test and an expansion aligned by `AtParameters`,
`MWRecovery.shell` now gives `HasSum` with sum equal to the trace of the
restricted coefficients. Rewrite `Result.pairs` using `Result.value` and
the shared test map, then use the termwise equality. This argument
requires neither a choice of realization for every outside character nor
an interchange of iterated infinite sums. The hypotheses retain the
spectral expansion and the simultaneous coefficient recovery.
