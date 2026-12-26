# Integral orbits in a regular toral stable class

`Langlands.Ngo.FiniteIntegralOrbitsStatement` is an internal finiteness step for the local count of Ngô §8.2. Let $k$ be a nonarchimedean local field and $d$ a `ReductiveLieOrbit` with smooth integral model. The datum already includes finiteness of the rational conjugacy classes in its geometric orbit. The conclusion concerns the finer equivalence relation on integral Lie sections given by conjugation by the integral points of the model.

`ReductiveLieOrbit.HasRegularToralPoint` asks that over the chosen separable closure the **base point** be conjugate to a tangent vector in the torus of a split pinning with every root differential nonzero. Here `lieSectionEquiv` takes care of the section coordinates, `GeometricLie.extend` changes coefficients, and `kernelBaseChangeLinearEquiv` identifies the tangent vector of the group after base change with a vector over the extension field of the original group.

Under these hypotheses the set `d.integralOrbits` of integral orbits in the stable class is finite. This statement does not deduce the regular toral witness or smoothness from pinned descent data. The relation to twisted isomorphism classes is the comparison in `CompletedIntegralOrbitsStatement`.
