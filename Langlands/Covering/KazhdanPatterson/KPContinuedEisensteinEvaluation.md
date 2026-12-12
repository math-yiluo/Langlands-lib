# Continuous linear evaluation of continued Kazhdan–Patterson Eisenstein series

`kpContinuedEisensteinEvaluation` gives a continuous linear functional on a
space of inducing sections for each regular value of the spectral parameter
and each fixed group element. The section model maps linearly into the inducing
sections with continuous point evaluations. The scalar continuation is
meromorphic for every input on a common regular set and agrees with the
Eisenstein sum on the chamber of absolute convergence.

On that chamber, `exists_linearEvaluation_kpEisensteinSeries` writes the
Eisenstein sum as an integral against counting measure on the rational Borel
cosets. Each summand is a scalar multiple of a section evaluation by
`flatBorelFamily`. The summable majorants of
`hasSummableBorelMajorants_flatBorelFamily` give integrability for every
input, and `integrableLinearKernelContinuity` makes the integral continuous
and linear. This supplies the open chamber needed by
`meromorphicLinearEvaluation`, which gives the continuous linear functional at
each point of the common regular set.

The fixed-level model `kpFixedLevelSectionSpace` supplies the section map and
its continuous point evaluations. At finite level its complete metrizability
gives the Baire and sequential space hypotheses for the continuation argument.
