# The split quotient measure

This is a measure calculation for the archimedean split reduction of AGIKMS v3, §1.7, Theorem 1.8.1 and §§2.1–2.3. It identifies a single measure for each target label from the split models and the gallery product law.

`RootSpectrum.splitMeasure` takes the quotient given by `unitMeasure` with an arbitrary initial system of bases and parameter one. Given `SplitWalls` with bases $B$, parameter $r\ne0$ and relative wall scales $q$, `SplitWalls.splitMeasure_eq` proves

$$
  \operatorname{splitMeasure}(j) =
  \left(\prod_{\alpha\in\operatorname{crossings}(\mathrm{base},j)}q(\alpha)\right)
  \mathbin{\cdot} B.\operatorname{labelMeasure}(r,j).
$$

In fact `SplitWalls.unitMeasure_eq` proves this formula with any starting bases $C$ and nonzero parameter $s$ in the unit measure construction. The original and changed quotient measures at a given wall both become the same ambient measure from the inner split integral after multiplication by their respective scales. `SplitWall.remeasure` proves this using `quotientScale_spec` in both the real and complex cases. The scale for the unit bases is one on the indicated directions by the vector criterion. `RelativeVolume.gallery` now gives the formula, with `RelativeVolume.label` transporting the result from the ratio lift to the original lift.

Given `SplitCharts`, `SplitCharts.unitMeasure_eq` therefore identifies every such unit measure with `splitMeasure` by computing both relative to the same bases. This uses the split models and their compatibility with the spectrum. It needs no stability of an inducing parameter, ambient product tests or Jacquet existence. Identification with a prescribed measure still requires checking its normalization, for example by the displayed formula.
