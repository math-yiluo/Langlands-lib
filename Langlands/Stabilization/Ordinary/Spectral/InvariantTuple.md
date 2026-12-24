# The invariant radius sum on a common component level

Arthur, *A stable trace formula I*, §§1–3, pp. 13–15, 26–27 and 36–38, uses tests extended by the outside unit, invariant subtraction (2.2) and (3.2), and summation over the radius (3.4). This module assembles the connected constructions on the same tuple of component tests used by `TraceFormula.Ordinary.discreteAt`. The sum is over the finite global component index set of `G`, with coefficient one for each component.

## Identification of the ambient test

For `L : D.Level` of a `DiscreteSystem` on a global K-group, `InvariantTuple L` specifies an ordinary Levi system, inputs, level, transforms and spectra in each component. It requires the unrefined norm-one trace summation at every Levi. The top Levi must be presented by the component itself, with the identity inclusion after transport. Its `Presentation` records the group scheme, central datum and level together. The equality `sameLevel` identifies these data with the ones defining the corresponding factor of `L.Tests`. In particular `places` gives the common set of places.

The map `test i` projects to component $i$ and transports along this equality. This retains the central character, projection measure, outside unit and test submodule. There is no choice of a linear change of coordinates on the tests.

## Summation

`atRadius t` and `full` are the sums of the pullbacks of `InvariantRadius.form` and `InvariantRadius.total`. Their evaluation lemmas express the result directly in terms of `invariantAt` and `invariant`. `hasSum_atRadius` adds the connected summations. Each summand vanishes outside its `centralRadii`, so `atRadius_zero` holds outside the union `radii`. With a lower bound $\delta$ on this union, `hasSum_translate` gives

$$
\sum_{t\ge 0} I_{t+\delta}(f)=I(f).
$$

In particular, `hasSum_nonneg` gives the zero-shift case with no additional bound. For applications to §10, pp. 141–142, this is the ordinary input for the radius summation. No compatibility between the discrete part of a `Spectrum` and the separate discrete spectral data of `D` follows merely from using the same tests. The results do not include that comparison, any endoscopic transfer or the multiplier estimate (3.3).
