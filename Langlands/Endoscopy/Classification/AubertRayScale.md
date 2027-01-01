# Central translations in the two index conventions

The index correction for principal matching in `AubertRowScale` multiplies all transfer factors by the same unit. The support geometry and the relative factors of the central translations should be available in the original normalization. Here the two systems use the same initial rational representatives. For `MatchingData.ofFactors` this agreement with `scaled` holds by definition, since the choice uses the norm datum and the finite order of the twist.

## Changing the weights on measured lists

`PrincipalCuts.Reweights rows rows'` says that every row of `rows` occurs in `rows'` after replacing its factor function. It preserves the two lists as lists of measured orbits, including the discriminants. It is a one-way condition and does not imply equivalence of the matching equations.

`Reweights.saturate` extends the condition to the closure under changes of representatives. The proof proceeds by induction on `RepresentativeClosure`. At a change of representatives, carry the new function along the inverse of the source bijection and set its value to one off the new source list. The bijections and the two measure comparisons are unchanged. In particular the construction also applies when the twisted list is empty.

Given reweighting in both directions, `MeasuredMotion.reweight` first recovers an original row for each new one. It uses the original motion with the same exceptional polynomial. Each resulting translated row can then be reweighted in the forward direction. The two adaptation conditions and the bijections along the central translations concern only the measured lists.

## Rational charts

`MatchingData.reweights` compares two systems on the same norm datum in the same charts, with equal initial source representatives. Their two lists agree on each regular row by the definitions of `Rational.row` and `Row.push`. This gives both directions for a change of normalization preserving the representatives.

In `CentralRay.scaled`, the preceding argument transports measured motion on the saturated rows. The second ingredient `CentralParameter.OnChambers` only reads the relative roots and cycles of the transfer factors. These are unchanged by `scaledFactors`, so the same central parameter, characters and central elements work.

`PrincipalData.RationalRays.scaled` keeps the levels, compactness and support witnesses for each family of tests. `PrincipalData.MatrixRays.scaled` keeps the fixed matrix rays. Both reuse the pinned chamber comparison at each sufficiently large power and apply `CentralRay.scaled` at every relevant Weyl index.
