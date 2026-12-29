# Split diagonals for the classical forms

`AtLevel.flag` regards a parabolic pair whose regular element is the
matrix of the Levi level as a flag with labels the negative exponents.
The sign comes from the convention for the regular matrix of a flag.
The lemmas in `RootModel.SplitShape` verify the diagonal shape and
descent used in the signed slice spanning argument of
`ArchimedeanCentralSlices`.

For the general linear group with the identity matrix reading and the
usual adjoint, `linear` uses the full Lie algebra and the flag scalar
lemma. For the forms, `form_diag` uses the diagonal lemma for `FormLie`
under `FixedAxes`. In both cases self-adjointness makes diagonal entries
real. On a form the diagonal equation for membership in the Lie algebra
then makes paired entries negatives of each other.

For a reversal there is at most one fixed index, so the condition on
distinct fixed axes is vacuous. This handles the symplectic and odd
orthogonal models and the split even forms with trivial descent. In
`unitary` the negative reversal fixes every signed slice by oddness.
The lemmas `orthogonal` and `special` also treat the nonsplit real even
forms when the scalar involution is trivial and descent changes the last
sign. Both middle coordinates are then fixed by the pairing and have
diagonal entry zero. This gives opposition for the usual reversal and
invariance of the signed slices under the last sign change.
