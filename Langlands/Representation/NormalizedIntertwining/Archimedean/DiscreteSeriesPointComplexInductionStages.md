# Induction in stages with complex inner exponents

Fix a contiguous refinement of a block shape over an `RCLike` field, with
smooth compact Iwasawa factors for the ambient group and each coarse block
group. If every fine inducing block has an admissible \((\mathfrak g,K)\)-module,
`ComplexNormalizedInductionStagesStatement` identifies grouped and flattened
normalized induction as submodules of compact-finite scalar functions. The
inner and outer exponents are complex. Each fine exponent is its inner
exponent plus its coarse block's outer exponent.

Fine-block admissibility and the coarse compact factors give the compact
slice membership at zero inner exponents. The proof transports these
slices using `refinedParameterTransport`. The inducing character factors by
`complexRefinedInducingCharacter`. This factorization and the decomposition
of the fine unipotent radical give the covariance conditions for flattening
a grouped function. In the reverse direction, the transported compact
slices have values in the inner induced spaces. Coarse parabolic covariance
then extends the slice condition from the compact subgroup to the whole
group. This extends the scalar-model argument of `normalizedInductionStages`
to the parameters used in the internal refinement slice formula.
