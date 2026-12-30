# Rank-one wall tests from split coroot charts

Consider the source pair \(S\) of a pinned path \(Z\) with simultaneous
paths \(H\), root bases \(B\) and a Hilbert representation \(\sigma\)
of the source zero Levi. Assume the split centre of \(L\) is the full
lattice and the split twist fits \(L\). In the even orthogonal case
assume that any occurring antidiagonal Lie entry has equal level
exponents at its row and column. The parameter \(\varphi\) is bounded.
The additive character parameter \(u\) is a unit and the block measure
parameter \(m\) is positive.

For every positive absolute coroot \(\alpha\) restricting into the
initial positive set of \(H\), impose triviality of
`φ.rootValue α` on the positive real elements of the complex Weil
group. Use `RealWeil.ofComplex` to evaluate these elements in the real
case.

The group hypotheses `RootModel.RealCharts` and
`RootModel.ComplexCharts` concern each signed absolute coroot whose
direction is a wall from one chamber to the next. They require a
continuous homomorphism from the corresponding \(\mathrm{SL}_2\)
satisfying `RootMap` with the pulled back diagonal cocharacter vector.
This includes compatibility with compact subgroups, the two radicals
and the split exponential. The lower and upper subgroups use the
inversion bases of \(B\), with the upper parameter negated. In the
real case the tests use `UnitCoordinate` at parameter one. In the
complex case `ComplexCoordinate` uses a real orthonormal basis of
\(\mathbb C\) on each side. The frame must read the diagonal elements
at \(-1\) or on the unit circle as the indicated cocharacter.

* `real_roots` uses the real charts and `BlockAction` with the
  determinants `φ.realBlockSign` for the real component `component`.
  It proves `RealRoots` for the standardization of the graded real
  spectrum with field factor one.
* `complex_roots` uses the complex charts, trivial component and
  `TorusAction` with the coordinate block determinants at every
  unit circle element. It proves `ComplexRoots` for the
  standardization of the graded complex spectrum with field factor two.

For each adjacent pair, `grading_onto` and `signed_direction` supply
the signed coroot. The two orientations have the same degree and
inverse characters by `ArchimedeanSplitSpectrum`. The scaled axis
equals the chart vector by `coroot_axis`. The lattice action from
`ArchimedeanTorusAction` therefore gives the required scalar at the
central element or on the compact torus. The chamber lifts preserve
the inducing action.

When \(\sigma\) is irreducible and unitary, `real_split_tests` and
`complex_split_tests` give `WallTests` for the original spectra at the
respective root volume scales \(\sqrt{|u|}\) and
\(\sqrt{\lVert u\rVert}\sqrt{2}\). The rank-one coordinates count
the real dimensions of the inversion spaces. This count is unchanged
by standardization, so the termwise scale calculation of
`ArchimedeanGradedScales` gives the volume ratio used by
`RootSpectrum.changeCharacter`. The chart existence and the
representation action are hypotheses of these results.
