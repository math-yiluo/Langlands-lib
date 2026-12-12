# The finite Euler normalization of the Gauss root character

Kazhdan and Patterson use a completed root L-function in Theorem II.2.3
and a finite root L-function in the expression on p. 130 of *Metaplectic
forms*. For a Hecke extension \(\chi\) of the Gauss character, the base
root character is \(\chi_{\mathrm{root}}=\chi^{-1}\|\cdot\|^{-n}\).
At a flat parameter \(\nu\), `kpRankTwoGaussShiftedRootCharacter` twists
it by the idele norm to power \(t=n(\nu_0-\nu_1)\). This shifted character
is also the root character obtained from the norm-twisted Hecke extension.

`exists_kpRankTwoGaussEulerNormalizer` supplies an entire \(H(\nu)\)
such that \(H(\nu)\Lambda(1+t)\) times the reciprocal finite Euler product
at \(1\) for the shifted character is \(1\), on the positive chamber
where \(\Lambda\) is analytic at \(1+t\). The proof applies
`IsCompletedLFunction.exists_mul_mul_eq_one` at \(1+t\) using the absolute
exponent \(n(\sigma-1)\) of the base root character. The identity
`finiteTateFactor_mul_normPower` moves the shift from the spectral parameter
to the Euler-product character, place by place. The normalizer is the
product of the reciprocal archimedean factors, composed with \(1+t\).
