# Projection and the fibre trace formula

`Langlands.Endoscopy.Generic.principalReads` proves
`PrincipalReadsStatement`. It is `principalReads_of_coordinates` applied to
`tableCoordinates`, the proof of `TableCoordinatesStatement` in the module
`Langlands.Endoscopy.Generic.TableCoordinatesProof`.

`principalReads_of_coordinates` first applies `TableCoordinatesStatement` to
the chart. For the even orthogonal row this immediately gives the formula
on the average. In every other row one can use the identity involution in
that statement, since `FibreRestriction` uses the involution only in its
even orthogonal clause. Averaging over the identity changes no test.

The inverse of the specified involution squares to the identity, hence so
does its pullback. Linearity then gives idempotence of the average. For
a matching test in the projected principal relation there is a fixed test
with the same connected lift. Zero extension from the open subgroup and
pullback by the group identification are injective, so the two tests
coincide. Substitution into the trace formula on projected tests gives
the result.
