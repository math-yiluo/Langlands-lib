# Elliptic inversion and the real simultaneous image

This module gives the argument of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.9, I.4.11–13, in regular orbital coordinates. `Coordinates.image` is conditional on the geometric and analytic inputs specified below. It treats a diagram of test quotients with Haar measures fixed as on p. 96.

## Regular elliptic coordinates

`Coordinates` provides a family of finite blocks indexed by fibres. At each fibre the columns are the selected source rational orbits, the rows are the selected strongly regular endoscopic evaluations, and the matrix is `SimultaneousTransfer.FiniteBlock`. Its assumptions include equal cardinalities and separation of distinct columns by translations of the rows. `Rows` identifies the forward sum on cuspidal tests with the indicated rows of transfer. The system can index regular torus points across several components. The representative and weight of a point describe its orbital value by transport. The relation `relate` records pairs of points and the character value in the covariance condition of p. 101.

For a stable family $y$, `inverse` at a point with column $i$ and transport multiplier $w$ evaluates

$$w\frac{[Z_i:G_i]}{|I|}\sum_{j\in J} d_j^{-1/2}\Delta(j,i)^{-1} y_j.$$

Here $I,J$ are the two finite index sets and $d_j^{1/2}$ is the block's `root`. The proof of `inverse_covariant` uses the transport rule. `Tori.proper` requires compact bounds in the target tori to give compact bounds on all corresponding source points, in spaces including singular points. `inverse_bounded` uses this to control the support of the inverse sum from compact support of the stable values.

## Local regularity and descent

A `Patch` describes the source exponential chart at a semisimple point and the branches of the diagram over it. `enumerate` gives a bijection at each sufficiently small regular point comparing individual inverse coefficients and evaluations with those in the chart. `Patch.formula` reindexes the finite sum along this bijection. `Patch.inverse_regular` applies `RealRoot.smooth_inverseSum` to extend the signed inverse family smoothly.

`Descent` provides stable compactness and signed regularity, the source range criterion for compact covariant families satisfying signed regularity, transport of source evaluations, and separation of the respective cuspidal spaces by the selected evaluations. `detect` uses the left inverse of each finite matrix and source separation. `lift` applies the source range criterion to the inverse family, then the right inverse on each block and stable separation. The latter uses that transfer maps cuspidal functions to invariant stable cuspidal families.

## Projected image

`maps_cuspidal` proves that last inclusion from `Layers.Comparison` by vanishing of source constant terms. `image` uses the filtered injectivity and lifting lemmas with the cuspidal results. It concludes injectivity of projection and of transfer, equality of the range with the projection of `Diagram.simultaneous`, and equality of the cuspidal image with `Diagram.cuspidalTarget`. The extended family imposes pair automorphism invariance, equality at relevant restrictions and zero at irrelevant restrictions. The hypotheses include coverage, comparison of constant terms, source grading, the target leading condition and detection and lifting on proper Levi graded pieces. Establishing those hypotheses, the elliptic coordinates, and descent for a given real K-space requires further results.
