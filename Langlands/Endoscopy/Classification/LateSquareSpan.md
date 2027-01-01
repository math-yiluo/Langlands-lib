# Generating identity-component tests by squares

`LateSquareSpanStatement` is an internal linear algebra step for using
the product comparison in Arthur, *The Endoscopic Classification of
Representations*, §7.4 (7.4.7)–(7.4.16), and Mok, *Endoscopic
classification of representations of quasi-split unitary groups*,
arXiv:1206.0882v5, §8.4 (8.4.1)–(8.4.10). It concerns the variable
places when the comparison is available on squares with a common
normalization.

For a `LocalGroup` with identity subgroup of index one or two, every
identity-supported Schwartz–Bruhat function belongs to the complex
linear span of the underlying functions of `IsIdentitySquare` tests.
These are full Hecke squares plus their sign-weighted copies, with the
trivial sign allowed at index one. All convolutions use the full Haar
measure.

For a finite family of such groups, let a function of identity tests
take values in a complex module. Assume it satisfies `AdditiveProduct`
and `HomogeneousProduct`, which express separate linearity by changing
one test at a time. If it takes values in a fixed submodule on tuples of
squares, then it takes values in that submodule everywhere. This
applies to a pair consisting of a test and a vector of values when both
are separately linear. The statement gives no extension for a family
scaled by arbitrary positive numbers depending on the tuple.
