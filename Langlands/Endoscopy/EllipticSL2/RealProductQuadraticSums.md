# Finite combinations of quadratic transfers

This module derives a comparison on formal finite combinations from
`RealProductFiniteTransfer`, `RealProductQuadraticOrbital`,
`RealProductQuadraticCentral` and `ArchCentralFiniteSums`.

## Tests and measurements

Let \(d\) be nonsquare over the number field \(K\) and at the finite family
of distinct real places selected by \(r\). A `PureSource` consists of a
real \(\mathrm{SL}_2\) test at each such place and one Schwartz–Bruhat
test on the coordinates at a finite set \(S\) of finite places.
`QuadraticTest` also allows the real part to be an auxiliary test tuple.
For continuous torus characters \(\theta_i\) we use the inverse pullbacks
by `realPolar`, denoted by `polarFamily`. The comparison theorems require
\(\theta_i(-1)=-1\). The pullbacks are smooth on units, satisfy `IsChi`
under this sign hypothesis, and their root parameters times
\(\theta_i\) on the Hilbert image are one.

`sourceSum` includes a finitely supported combination in the source side.
`transferSum` applies `classicalTransfer` to the real tests, leaves the
finite test unchanged and adds coefficients at coincident images. Its
parameters are fixed independently of all sample and target lifts.

* `quadraticRows` evaluates the two presentations on regular rational rows
  with finite coordinates in \(W\). The finite sample is multiplied by
  the product of all finite components of the Hecke character \(\xi\)
  of \(K(\sqrt d)\) on the chosen principal lift \(X(v)\).
* `quadraticValues` uses a finite set of central tuples \(z_j\) and
  signed Jordan quotient measures \(A_{ji}(b)\). On the source it forms
  the orbital sum with finitely supported local coefficients \(p_{j,e}\)
  for each sign pattern \(e\). Each auxiliary mass \(c_k\) is multiplied
  by the finite product on its own lift \(x_k\) before evaluation.

The real group measures \(\mu_i\) are Haar for the Borel structure,
\(u_i\) lies outside the norm subgroup, and `CompatibleOrbits` holds for
the given \(\mu_i,dt_i\) and the orbit measures \(\nu_i\) at every regular
torus element. The lifts \(X(v)\) project to their samples under the
Hilbert map followed by real localization.

## Equality and uniqueness

`quadratic_aligned` proves regular row equality for any family of finite
combinations indexed by a group. The relative character is trivial. The
proof pulls linear combinations back along both maps by
`Finsupp.linearCombination_mapDomain`, then uses `classicalTransfer_rows`.
It needs no injectivity of transfer.

For nonempty real index set and open \(W\), `quadratic_sums_iff` identifies
singular equality on **all** these combinations with `FiniteOrbitInterpolation`.
Taking a singleton with coefficient one gives the pure graph criterion
`finiteAuxiliary_graph_iff`. In the other direction `AlignedSums.values`
passes regular equality through the interpolable functional. This equivalence
does not require a normalization of \(\xi\) or a projection hypothesis on \(x\).

Now suppose \(K\) is totally real, \(r\) covers every real place, the \(z_j\)
are distinct, and \(x_k\) projects to \(z_{\pi(k)}\). Assume `FiniteNormalization`
on a neighbourhood of the local coordinates of a finite tuple, possibly
using a different set of finite places. It says that the square of the
finite product equals the product of the \(\theta_i\) on every lifted
regular sample there. By `finiteOrbitInterpolation_measured_iff`,
`quadratic_sums_measured_iff` gives precisely the condition

\[
p_{j,e}(v) =
  \left(\sum_{\pi(k)=j} c_k(v)\right)
  \prod_i \frac{\operatorname{sign}(e_i)\,C_i}
                    {\operatorname{scale}(A_{ji}(e_i))},
\qquad C=\mathrm{factors}(\mu,dt,\mathrm{realLambda}\circ a,t).
\]

`UniformQuadraticSums` quantifies over all the odd characters, normalization
neighbourhoods, normalized Hecke characters and projecting target lifts.
Its formulation has no regular sample lift or auxiliary scale parameter.
`uniformQuadraticSums_iff` uses `sampleUnit` and unit scale in one direction
and arbitrary projecting samples and scales in the other. The resulting
equivalence transports the uniqueness criterion for uniform interpolation.
`existsUnique_uniformQuadraticSums_iff` says exactly that every used target
has a diagonal central sign, or `LocalRow d W` is empty. A nondiagonal used
target makes the universal assertion vacuous because no lift family exists.
In that case uniqueness requires the coefficient space to be trivial.
