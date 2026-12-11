# Generalized fixed spaces of split exponential perturbations

Let \(A\) be an endomorphism of a finite-dimensional real normed vector
space, with \(\operatorname{im}(A-1)\) complementary to \(\ker(A-1)\).
`exponentialTransverseBlock` compresses \(A\exp(T)-1\) to
\(\operatorname{im}(A-1)\) by projecting along \(\ker(A-1)\).
At \(T=0\) the compression is injective by complementarity, hence
invertible by finite-dimensionality. Invertibility persists for small \(T\)
by continuity of the exponential and openness of invertibility.

If \(T\) commutes with \(A\), the two summands are preserved by
\(A\exp(T)-1\) and by \(\exp(T)-1\). For small \(T\) the transverse
restriction is invertible, so a vector killed by a power of
\(A\exp(T)-1\) has zero transverse component. On \(\ker(A-1)\) the
two differences and their powers agree. The comparison in
`ExponentialDifferenceFactor` now identifies the generalized fixed
space of \(A\exp(T)\) with the intersection of \(\ker(A-1)\) and
the generalized zero eigenspace of \(T\).
