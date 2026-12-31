# Proof of the parameter trace comparison

`parameterTrace` applies `HeckeParameterSlice.result` to the realization
in the comparison data. `heckeFamily` gives matching representatives.
For a fixed matching family intersect the eventual condition of
`levelCorrections` with the upper set obtained from `heckeLevels` for the
ambient test's support bound. This gives the level representative before
introducing the parameter.

Use `AtParameters.same` and the slice's `value` to identify the ambient
trace with the parameter form. Its `pairs` formula gives the shell sum.
At the chosen parameter the original correction of the simple family
satisfies `LevelCorrections.Value` uniquely by `levelCorrections`.
`familyTrace` uses the balance in `AtParameters.simple` and the site
assemblies to sum the packet series to the form minus this correction.
Uniqueness of `HasSum` and cancellation of subtraction give the converse.
