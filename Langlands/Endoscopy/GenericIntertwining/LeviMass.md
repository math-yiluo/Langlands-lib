# Level normalization before Weyl translation

The comparison of AGIKMS v3, §1.7 and §2.1, relates the same-Levi integral to the Weyl integral. This module checks the quotient measure in that comparison for the compact nonarchimedean models of `LeviScaling`.

Let \(P'=w^{-1}Qw\). The quotient of \(N_{P'}\) by its intersection with \(N_P\) maps by conjugation to the Weyl quotient of \(N_Q\). `Lift.leviPatch` is the image in the first quotient of the elements in the level subgroup \(K\). If the representative of \(w\) belongs to \(K\), conjugation and its inverse preserve membership in \(K\). Accordingly `quotient_leviPatch` identifies this image with the inverse image of the Weyl patch. `quotient_right` checks on representatives that the quotient homeomorphism intertwines right translations by the corresponding elements. This gives transport of right invariance in both directions by the composition rule for pushforwards.

`QuotientMass.of_levi` deduces the Weyl quotient normalization from right invariance on the same-Levi quotient and mass \(\mu_0(\mathcal O_k)^{\mathrm{inversionDimension}(w)}\) of its level patch. Conversely `IntegralFamily.exists_levi_measure` takes the measure given by a counted chart of the Weyl inversion group and pushes it back through the inverse homeomorphism. This constructs a same-Levi measure with both properties.

`LeviPresentation.of_level` combines this criterion with meromorphy in the compact picture and one common interior point of the two integral regions. These yield the presentation used for the eventual Weyl decomposition and scaling law. Existence of the measure alone does not assert convergence of a same-Levi family for it.
