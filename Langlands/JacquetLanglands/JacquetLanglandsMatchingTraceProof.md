# From local character values to matching traces

`jacquetLanglandsMatchingTrace` proves
`JacquetLanglandsMatchingTraceStatement.{u, uV, uW}`. It gives the regular-support
trace comparison of Deligne–Kazhdan–Vignéras (1984, B.2.a, printed p. 83).
The [trace statement](JacquetLanglandsMatchingTraceStatement.md) describes the
scope and sign convention.

`regularEllipticCorrespondence` and `exists_corresponds` supply corresponding
elements for every point on the two supports. The Jacquet–Langlands relation
therefore gives a local character value at each such point. Uniqueness of
`HasLocalValue` makes these values locally constant on the open support of a
test. Extending them by zero on its open complement defines a locally constant
multiplier. On a neighborhood of each support point the distribution agrees
with integration against this multiplier. `Distribution.openRestrictionLocality`
then gives the same identity on the whole test.

At a corresponding pair, `HasCharacterValue.conjugate` gives a single value on
each conjugacy class. The split test is multiplied by its local character
values and the division test by its local character values times
\((-1)^{n-1}\). By the character relation this multiplies both orbital integrals
by the same scalar. The two weighted tests thus match, and each remains
Schwartz–Bruhat and supported on its original regular locus. Applying
`divisionMatchingIntegral` equates their Haar integrals and hence gives the
signed identity of the original distribution values.
