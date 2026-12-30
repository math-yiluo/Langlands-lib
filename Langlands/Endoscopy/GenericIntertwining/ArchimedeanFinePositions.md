# Affine positions on a split refinement

Let \(A\) be a parabolic pair in the zero Levi of \(P\). The split
part of the refinement is identified with the product of the split
parts of \(A\) and \(P\). Fix a real-linear, complex-valued parameter \(x\)
on the split space of \(A\), an outer vector \(H\) for \(P\), and
a nonzero real scale \(e\).

`Wall.Position.OnCoroot` means that a vector \(v\) has coordinates
\((Y,ecH)\) in this product, where \(c\) is real and nonzero. The
position must have slope \(c\) and offset \(x(Y)/e\). Its compact type
is unrestricted by this condition.

`RootSpectrum.matches_of_coroots` applies this test to each direction
\(\gamma\) crossed by the refined lift. Suppose the axis multiplied by
\(ed\) passes the test, with \(d\) a positive integer. Suppose also that
the block expansion at arguments \(a,s\) gives a single position with
the prescribed type and coefficients \(da,ds\). Dividing the vector by
\(ed\) gives outer coefficient \(c/d\) and inner vector \(Y/(ed)\).
Inserting these values in the block expansion gives exactly the required
slope and offset. Concatenating the singleton lists gives the list in
the assumed expansion of the outer wall spectrum, in the order of the
refined directions. This proves `MatchesPositions`.

For a pinned path with full split centre and `RootModel.EvenEntries`,
`WeylLift.refined_positive` and `RootModel.positive_direction` realize
each such direction by a positive classical weight. The scaled axis at
the base label equals the matrix evaluation of the corresponding
cocharacter by `scaledAxis_eq`.

`PinnedPath.real_matches` and `PinnedPath.complex_matches` use the
angular projection of a bounded split parameter for the fine spectrum.
They assume the outer expansion and the cocharacter test for each
representing weight. They further require that the original Weil value
at \(j\) be \((-1)^b\) for the indicated real parity \(b\), or that
the original values on the unit circle be \(z^k\) for an integer \(k\)
of the indicated absolute weight. The angular projections preserve
these values and are trivial on the positive real subgroup. The
two oriented spectra in `ArchimedeanSplitSpectrum` therefore supply
the necessary singleton on the positive side. The expansions in
`ArchimedeanAngularPositions` give the block calculation above, with
\(e=1\) over the reals and \(e=2\) over the complex numbers.
