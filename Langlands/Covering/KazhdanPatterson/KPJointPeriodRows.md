# Continuous rows for a discrete quotient period

`kpQuotientConvolution` integrates `quotientRightRegular` against a
compactly supported continuous complex test $f$ with respect to Haar
measure. The discrete subgroup $\Gamma$ carries counting measure and the
measure on $\Gamma\backslash G$ is compatible with these choices. Assume
$G$ is locally compact, Hausdorff and second countable.

`kpQuotientConvolution.diagonal` identifies a continuous diagonal in the
sense of `RankTwoMoments.HasContinuousDiagonal`. In particular it requires
no global trace class assumption. The proof uses `quotientConvolutionKernel`
to obtain a continuous family $k(x)$ of vectors in $L^2(\Gamma\backslash G)$
representing the convolution pairings. Left invariance of these pairings
gives descent to the quotient. The pointwise representation of the
integrated operator follows from `integratedTranslationPointwise`.

To evaluate a single row, apply `quotientL2Unfolding` to the function
$b\mapsto\overline{f(x^{-1}b)}$. Left invariance of Haar measure identifies
the resulting vector with $k(x)$ by its inner products. Its continuous
representative at $\Gamma x$ is the conjugate of the sum of
$f(x^{-1}\gamma x)$ over $\gamma\in\Gamma$ by
`quotientAverage_count_star_eq`. Conjugation in the definition of the
diagonal thus recovers `twistedKernelDiagonal` with identity twist.
