# Integration on a set with local distribution values

The theorem `Langlands.JacquetLanglands.HasLocalValue.integrable_mul_and_eq_integral`
applies to a distribution with specified local values on a set containing the
support of a Schwartz–Bruhat function. The product of the test function and
the values is integrable, and its integral is the evaluation of the
distribution on the test function.

On the clopen support of the test function, `HasLocalValue.unique` identifies
the specified value with the constant from each local presentation of the
distribution. Extending these values by zero off the support gives a locally
constant function. Its product with the test function is again a test function,
so it is integrable.

Subtract the density of that locally constant extension from the original
distribution. The difference restricts to zero on a neighbourhood of each
point of the support. Open restriction locality places the difference on the
complement of the support, where it annihilates the test function. Evaluating
the density then gives the asserted integral.

The argument derives the test function identity from the local presentation
`HasLocalValue` in `Langlands.JacquetLanglands.LocalCharacter` and the proved
open restriction locality in
`Langlands.HarmonicAnalysis.Distribution.OpenRestrictionLocalityProof`.
