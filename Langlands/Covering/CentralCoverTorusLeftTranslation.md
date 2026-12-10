# Left translation of smooth torus sections

On a finite central covering, let \(x\) be a covering-group element. Left
translation sends a function \(f\) to \(e \mapsto f(xe)\).
`CoverSmoothTorusLeftTranslationStatement` gives sufficient conditions for the
translated function to belong to a second smooth torus inducing space. The
conjugate by \(x\) of each element of the second invariance subgroup must belong
to the first invariance subgroup. Conjugation by \(x\) must also send each
element of the second inducing subgroup to an element of the first with the
same normalized character value, including the half-modulus factor. Both
Iwasawa height functions use the same compact subgroup.

`coverSmoothTorusLeftTranslation` proves the new left transformation laws by
associativity and uses the left-translation result for the mixed invariant
derivatives in `CentralCoverCompactAverageSmooth`. The moderate-growth
estimate follows from submultiplicativity of the normalized adelic matrix
height. Applying the estimate also to \(x^{-1}\) handles negative growth
exponents. The zero-dimensional matrix representation gives a constant source
norm.

`IsInfiniteSubgroupFinite.leftTranslate` preserves compact finiteness at the
same right compact subgroup. Left translation commutes with each right
translation, so the new orbit span is a linear image of the original
finite-dimensional span.
