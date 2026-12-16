# The continuous height cutoff under a Hecke word

`LineWordAction` expresses scalar covariance on the relative imaginary
line. Convolving one Eisenstein series with a word-indexed test must give
the convolution with the original test multiplied by the value of the word
at that line parameter. The definition imposes this identity pointwise
for every inducing index, real parameter, group element and word.

`lineGram_word` moves that scalar outside truncation by restricting the
full truncation identity `truncation_const_mul` to norm-one arguments.
The scalar multiplies the first factor of the mixed Gram integral. The
comparison with the continuous height cutoff then follows from
`lineGram_truncation` applied to the translated test and the unchanged
second test.

`ExactPairings.word_asymptotic` assumes standard expansions for the two
original convolutions, an Eisenstein line expansion, exact pairings, a
square-integrable chart and the stated test, covariance and unitarity
conditions. It chooses signs using `ExactPairings.weylCutoff_tail` and
identifies these labels with those in the exact diagonal formula using
`weylIndex_unique`. Given `PoleLocal` for each crossed coefficient, the
tail estimates give both `IsPoleNumerator` hypotheses. Applying
`DiagonalExpansion.lineAsymptotic` to the weighted comparison proves a
`LineAsymptotic` for the continuous cutoff after subtracting `weylAtom`
with the same central and spectral normalization. The argument requires
no standard expansions for the word-indexed tests.
