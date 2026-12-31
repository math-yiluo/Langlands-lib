# Complex torus parameters on a refined wall

## The same matrix in two Levis

For a tuple of continuous characters of the complex Weil group,
`ComplexClassical.dualCharacters` lists the characters of the standard
representation of the dual group, in the matrix order of
`ComplexClassicalAdjoint`. It uses the original list for the linear
family. For symplectic groups it inserts a trivial character before
appending the inverses in reverse order. For either orthogonal family
it appends the reversed inverses directly. The symplectic dual form and
the two orthogonal dual forms all admit these matrices by the reversal
and determinant formulas in that module.

`torusAdjoint L χ` uses this diagonal homomorphism as a split parameter
with trivial twist on any Levi of the given kind and rank. It specializes
to `symplecticAdjoint`, `oddAdjoint` and (in positive rank) `evenAdjoint`.
Unitary coordinate characters give compact image closure by the diagonal
torus bound. The identity matrix witnesses `LeviConjugate` between any
two choices of Levi. When the split action fits the fine Levi and its
split centre is full, `torusAdjoint_det` applies `block_det_of_full` and
reads off the original character at each `low` index.

## Radial values

For complex character data \(d_i\) with exponents \(s_i\),
`ArchimedeanClassical.torusExponent` on a split part is the real linear
form \(X\mapsto\sum_i 2s_i X_{ii}\), using the left coordinates. On the
standard complex Borels this is `bcExponent` or `evenExponent`. The
form on a refinement is the parabolic refinement of its restrictions
to the inner and outer split parts by matrix addition. On an axis of a
full split centre, evaluation of the diagonal cocharacter selects
\(2s_i\). Thus `PinnedPath.complexRadial_torus` follows from the block
determinant and `radialUnit_value`, which gives \(\exp(2ts_i)\) at
\(e^t\).

## One coarse crossing

`PinnedPath.complex_matches_torus` takes coarse and fine pinned paths
with their simultaneous weight and folded paths. Both have standard
Levis, the same first signed Weyl element and compatible split action
on the source. The fine pairs refine the source and target of the
coarse lift by inner pairs \(A,B\). The fine source has full split centre
and satisfies `RootModel.EvenEntries`, the level equality on supported
antidiagonal entries in the even case. The first lifts have the same
representative, whose inverse adjoint action sends the regular element
of \(B\) to that of \(A\). The first coarse crossing set is a singleton
\(\{\delta\}\).

The coordinate characters must be unitary and their `torusExponent`
must vanish on the coarse split part. The latter condition makes the
radial exponent the refinement of the inner form with zero outer form.
The identity conjugation gives `RefinesDiagonal`, so
`complex_matches_of_radial` applies. Both spectra use complex degree,
the same additive character scale \(u\in\mathbb C^\times\) and positive
volume \(m\). The fine parameter is taken in its angular part and the
coarse parameter in full. `MatchesPositions` compares the standardized
fine spectrum with the standardized coarse block at \(\delta\), using
the inner form and the coarse axis there. Standardization sets scale
and volume to one and keeps axes, grades and Weil blocks.
