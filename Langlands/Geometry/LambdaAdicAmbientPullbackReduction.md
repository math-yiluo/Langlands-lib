# Reduction of ambient λ-adic pullback coherence to finite levels

The finite-level comparison takes a sheaf of \(\mathcal O\)-modules on the small étale site to a module over the integral condensed coefficients on the small pro-étale site. `integralLevelComparison` uses the homomorphism of `integralLevelUpperStarIso`. The étale composition comparison in this direction is the inverse of `EtaleInverseImage.inverseImageComp`.

The étale source unit law follows from `EtaleInverseImage.inverseImageComp_id_source_app` by composing with the equality transport and cancelling the composition isomorphism. This law and the condensed pullback unit law imply the identity equation for the finite-level comparison once its composition equation holds.

`ambientComparison` applies the finite-level comparison objectwise to a tower and pastes it with the comparison for its inverse limit, the degree-zero embedding, and derived extension of scalars. `ambientComparison_eq` identifies its components with those of `ambientPullbackMap` by functoriality. The two ambient coherence theorems use the pasting laws in `PullbackComparisonCoherence` and the derived coherence in `LambdaAdicDerivedPullbackCoherence`. They apply to arbitrary schemes and towers of étale module sheaves under composition compatibility of the finite-level comparison.
