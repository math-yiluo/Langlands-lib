# Local integrals on separated generators

`sliceOperators` applies `SliceBoundsStatement` to the one global bound for
the parameter space. At each infinite place and each occurrence,
`LocalRangeStatement` supplies the common image space by compact admissibility.
At each finite place take the space fixed by the open level pulled back from
the global bound. This is finite-dimensional by the finite-place assumption.

Use `LocalActionStatement` to obtain a bounded continuous coefficient for
each chosen infinite image space. For a tuple of infinite occurrences use
those coefficients in `SliceTraceStatement`. This produces a single
continuous linear table before any separated generator or presentation is
chosen.

For an arbitrary such presentation the displayed factors are integrable by
continuity and compact support. The local translate bounds put the images in
the chosen subspaces. Outside the displayed places the functions are
indicators and the measures give those subgroups volume one since the level
contains the initial set. The normalized averaging conclusion of
`LocalRangeStatement` gives integrability and the projection or zero
formula according to the fixed spaces in `AdmissibleFactors`. The strong
integral identities follow from `LocalActionStatement`, as does the equality
of each infinite coefficient integral with its local operator trace.
