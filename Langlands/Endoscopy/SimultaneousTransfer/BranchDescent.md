# Local Fourier descent before ambient transfer

This is a conditional form of the inverse argument in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.12 pp. 98–101, (5)–(11). The regular interpolation uses the measured matching equations of I.2.4 pp. 34–35 and the character calculation of I.4.9 pp. 91–92. The formulation works with the two sides of the row identities separately. In particular `LocalFamily.ClassChart.BranchDescent` has no ambient forward transfer as a parameter.

## Local data

Work in characteristic zero with the descent laws and a common parameter chart. In a source domain `domain`, `descentTests` consists of Schwartz–Bruhat tests supported there whose orbital classes are cuspidal. At a parameter in the chosen locus the following data are required.

* The finite families of centralizer test spaces have orbital quotients \(A_y.Q\) and \(B_i.Q\). The source map `down` on `descentTests` has image the tuples compatible under transport at repeated classes. `RepeatedClasses` also requires equality of the Fourier constants and commutation with the Fourier operators under those transports.
* `mix` sends a source test \(f\) to the combination
  \[
    M_i(f)=\sum_y c_{iy} T_{iy}((\operatorname{down} f)_y)
  \]
  using the supplied centralizer transfers. Each \(B_i\) has a finite symmetry action, a regular subspace, a Fourier operator and a filter of regular indices. The Fourier identity for each \(T_{iy}\) holds in the corresponding germ quotient with the specified nonzero constants. Stable descents of cuspidal tuples are invariant. A `GermAction.Realization` over the ground field supplies the Lie chart and its expansion hypotheses.
* Each component sees a set of strong group rows, with a descended index and a nonzero multiplier for each visible row. The measured source matching sum is the multiplier times evaluation of \(M_i(f)\) there. On cuspidal target tuples the stable group evaluation is the same multiplier times evaluation of the stable descent. The descended indices are dense in the specified topology of each \(B_i\), where every quotient evaluation as a function of the index is continuous. The visible rows cover nearby rows over the locus, and the indices approach the respective filters uniformly on those fibers.
* Every invariant regular class in one component has an extension to a fixed tuple. Its visible row values are the scaled values of that class and vanish for all other components. `regularExtension` requires labeled fibers at the nonzero parameters in an open subdomain avoiding proper source orbits, and branch covers over the closure of those parameters. This hypothesis is on stable extensions and the geometry of their support. The construction of the source test for the extension is proved by `regularExtension.lift`.

## Proof

Assume compatibility and a Hausdorff zero-dimensional parameter space. By `branchLift_cuspidal` an extension has a source test in the specified domain solving every matching equation. In `recover`, cancellation of the nonzero multipliers, density, continuity and separation on orbital quotients identify the whole descended class from its visible rows. Consequently `isolate` realizes one invariant regular class as \(M_i(f)\) with all other components zero.

`transform` takes the Fourier transforms of the source descents with their constants and divides by the constant of the selected stable component. Transport compatibility and the source image identity give a test with those descents. The centralizer Fourier identities show that its germs are the Fourier germs of the previous \(M_k\), multiplied by the ratio of the constants at \(k\) and \(i\).

`solve` uses `LieChart.Expansion.fixed` to approximate the desired germ in each component by a Fourier transform of an invariant regular class. Isolation and transformation give that germ, with zero germs in the other components. A finite sum realizes all components simultaneously. In `near` the differences with the stable descents vanish eventually on the respective filters. Convergence and the finite cover turn this into equality of the matching rows on a common neighborhood over the locus.

`BranchPatches.germs` allows this construction or regular interpolation directly at each possible limit of the nonzero row parameters of each cuspidal tuple. Outside their closure the zero test suffices. The resulting reverse germs require no forward realization. With local compactness, forward germs and regular inversion blocks supplied separately, `ofBranchPatches` constructs `EllipticData` for use at either level of Levi induction. Existence of the local data for an arbitrary twisted family remains a separate hypothesis.
