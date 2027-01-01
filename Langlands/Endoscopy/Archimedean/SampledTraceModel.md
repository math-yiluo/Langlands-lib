# Building a trace model from induced characters and regular samples

`SampledTraceModelStatement` is a sufficient criterion for both bounds of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4 (1)–(2), pp. 461–462. It links the imaginary induced traces of IV.1.4, p. 433, to compact type interpolation. `TraceRealization` records the data needed for `TraceModel` with a prescribed transform, characters, action and inducing spectrum. The map `TraceRealization.model` keeps these choices.

## Transform and Weyl action

Take a rational twist with a topological action on a real reductive group of inner type, a base point, a unitary twisting character and a Haar measure. Use a Levi enumeration, inducing data and rational Weyl charts as in `RationalSpectralTransportStatement`. Use infinitesimal blocks with a common shifted labeling, equal Paley–Wiener data and the nonzero center intertwining coefficients of `CentralTransport`. Assume the ambient Weyl group is finite.

Assume the image of the imaginary induced character map is exactly the restrictions of Paley–Wiener families satisfying the chart compatibility equations. Then there is a unique complex linear map $\Phi$ to the full block spaces whose imaginary restrictions in the original coordinates are the prescribed induced characters. There is a rational Weyl action satisfying the chart formula that works for every sampling system below.

## Sampling assumptions and compact bounds

On each Levi choose a second basis in the same blocks. Assign its indices levels in $\mathbb N$ with finite fibres. Take an exhaustion of the compact types and `SampleLevel` data at each level, including the separation conditions and accumulation of intertwining samples. Require the following three comparisons.

* The integrated matrix coefficients cover the required scalar functions in the sense of `Covers`.
* At the samples the trace of each test agrees with a restriction expansion from its family $\Phi f$ in the sense of `Samples.Expands`.
* Each imaginary trace in the second basis belongs to the pointwise closed span of sampled traces on its assigned level.

The result supplies a `TraceRealization` for $\Phi$ and the given rational action in block coordinates. Its inducing spectrum uses the second basis, imaginary parameters and the assigned levels. Its interpolation has the given exhaustion as the lowest type sets. The result also gives `Tests.LinearBounds`. A finite bound on both compact types gives a uniform finite spectral bound. One algebraic linear section on all invariant families realizes each finite spectral support with a bound given by the union of single-type bounds.

The image step uses `InducedSpectralImageStatement`. Finiteness of the fibres of the ambient labels comes from the Cartan parameter comparison and the finite Weyl group. `SampleInterpolationStatement` supplies interpolation and the support link. The simultaneous section is the strengthening in `CompactTraceSectionStatement`. This criterion leaves the imaginary image assertion, center intertwiners and sampling hypotheses to be verified in an application.
