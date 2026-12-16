# Normalized joint tests after split-centre integration

For a source function $a$ of the infinite coordinates, `kpJointSplitSource` is the pointwise integral of its translates by the positive scalar section against a measure $\alpha$ on the positive reals. Both joint tests evaluate this integral by integrating the corresponding translated tests. The finite product and the covering weight at the given argument are constant with respect to the translating parameter, so the Bochner integral commutes with their multiplication.

`kpJointFullLinearTest_normalized` identifies the ordinary split average with the ordinary test of this integrated source, using normalization constant $1$. It follows directly from the positive central coordinate calculation in `KPJointSplitTest`.

Suppose $\alpha$ is a Borel Haar measure, the finite factors satisfy `kpJointFiniteData` and each infinite operator satisfies `MatchesSplitScalar`. Then `kpJointFiniteData.fullCoverTest_average` identifies the covering split average with $n$ times the covering test of the same integrated source. In the covering integral use `kpSplitIntegral_eq_pow` to replace the split coordinate by $t^n$, which introduces the factor $n$. The pointwise formula of `KPJointSplitTest` then uses the ordinary translate by $t$. Consequently `fullCoverTest_normalized` identifies the split average with normalization constant $n$ with the covering test of `kpJointSplitSource`.

All identities are pointwise, with the Bochner convention for nonintegrable functions. They do not assert compact support of the integrated source or convergence of orbital integrals.
