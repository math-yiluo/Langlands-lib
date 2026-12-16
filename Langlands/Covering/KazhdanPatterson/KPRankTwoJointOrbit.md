# Regular power orbits for the joint transfer in rank two

Let the covering degree $n$ be even. `kpRankTwoJointPair` uses a continuous compactly supported test spherical in each infinite coordinate, its transfer by a family of matching operators, and finite tests satisfying `kpTraceFiniteMatch`. The ordinary and covering adelic tests are assumed to have these factors in the sense of `kpJointFactoredPair`, including the unit conditions at almost all finite places. The covering function at infinity uses `kpArchAssembly` to evaluate the joint transfer on the pure infinite subgroup.

`kpRankTwoJointPair.orbit` gives equality of the projected covering orbital integral at the rational lift of $x^n$ and the ordinary one at $x$ whenever $x^n$ is regular semisimple. This includes both split and elliptic elements. The measures are those in a common geometric measure datum for the root $x$.

The proof uses the trace signs from `KPArchTraceSigns`. Regularity forces the trace of the root to be nonzero. `kpRankTwoTraceSigns_starFamily` supplies one family of coordinates representing the rational lift and identifying the finite stars. Use `kpTraceFiniteMatch.to_place` at finite places. At infinity `starOrbit_out` identifies the coordinates of `jointStarOrbit` with `kpJointConjugate` on every coset, so `jointTransfer_orbital` supplies precisely the weighted integral equality. Goodness follows from `kpTrace_good_power`. Apply `kpJointFactoredPair.orbit` to conclude.

`KPArchRadial.SignedTransferData.jointPair` specializes the hypotheses to the signed spherical source and its transferred kernel. It still requires the finite matching and the adelic factorizations. This orbital result does not compare the contributions of singular classes or the continuous spectrum.
