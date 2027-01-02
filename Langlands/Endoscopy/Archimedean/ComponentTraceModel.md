# Trace models on the real orbital component

`ComponentTraceModelStatement` gives the change of tests needed to use an ordinary model such as the one from `SampledTraceModelStatement` on a real K-space component. The application is the compact type comparison and transfer of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4–5, pp. 461–464.

Fix an orbital component, a real reductive structure on its group of points and a torsor chart. Choose the Cartan maximal compact of the real reductive structure. There is a linear identification $E$ from the representation tests to the component tests preserving each pointwise function. It works for every realization of the following kind.

Suppose the transform $\Phi$ on representation tests has a `TraceRealization` with infinitesimal block characters, label maps for a common shift, a specified Weyl action and an ordered inducing spectrum. Then $\Phi\circ E^{-1}$ satisfies `Tests.LinearBounds` on component tests for the same characters and Weyl action. There is also a component `TraceModel` with a `BlockPresentation` satisfying `AgreesOnTests`.

* For every set of spectral types, the equation that the transform of one test equals the corresponding projection of another is equivalent in the two models.
* For every type and twist dimension, membership in `twistSpan` is equivalent under precomposition of the tests with $E^{-1}$. The span uses entire parameter maps and transferred elliptic vectors. The corresponding equivalence holds for the finite coordinate condition `Expansion`.

These assertions follow by transporting the realization along the equality of test structures in `ComponentSmoothTestsStatement` and using `CompactTraceSectionStatement`. They allow a character identity proved on matching functions in the representation chart to be used in `ImaginaryMatches` on orbital tests. Constructing the realization and establishing that identity are separate hypotheses in such an application.
