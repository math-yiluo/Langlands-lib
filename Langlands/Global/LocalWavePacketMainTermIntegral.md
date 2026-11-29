# Limit of the integrated chamber kernels

`tendsto_integratedChamberKernels` gives the limit of the triple integral
in the Euclidean chamber model of Lapid's formula (18). The two spectral
coordinate maps \(A,A'\) are measure preserving for the specified product
measures and have the same central coordinate in the integral. For each
index \(w\), the difference in the first spectral space is
\(x-B_w^{-1}x'\), where \(B_w\) transports the first spectral frame to the
second. The coefficient \(D_w(x)_Q(\Lambda)\) is smooth and compactly
supported jointly in \((x,\Lambda)\) and satisfies the chamber wall
relations for every \(x\).

At fixed \(x\) and central coordinate, `exists_fixedCentralSlice` changes
the inner integral over the second relative coordinates to an integral
over the common relative space. The Riesz functional of the difference
becomes `dualParam R a y`. The supplied measure \(\nu'\) on the second
relative coordinates is a positive multiple of Lebesgue measure, and the
slice map pushes it to a positive multiple of relative Euclidean volume.
Multiplied by the full spectral and central Gram volumes, that multiple is
\(\lvert\det B_w\rvert\). Each slice is integrable by
`integrable_cM_exp`, which permits the finite sum over \(w\) to pass
through the inner integral.

`tendsto_integral_cM_exp` gives integrability of each normalized slice
integral as a function of \(x\) and convergence of its integral to the
integral of \(D_w(x)_{Q_0}(0)\) for any chamber \(Q_0\). Fubini's theorem
and the measure-preserving map \(A\) identify the outer two integrations
with integration in \(x\). If \(m\) is the central dimension and \(n\)
the full Levi dimension, the relative dimension is \(n-m\).
The factor \((2\pi)^{m-2n}\) thus contributes
\((2\pi)^{-(n-m)}\) to the relative integral and \((2\pi)^{-n}\) to the
outer spectral measure. The result is the integral of
\(\sum_w \lvert\det B_w\rvert D_w(x)_{Q_0}(0)\) against
`spectralMeasure n`.

Source. E. Lapid, *On Arthur's asymptotic inner product formula of
truncated Eisenstein series*, Clay Math. Proc. 13 (2011), §7, p. 326,
Lemma 8, and §8, p. 328, formula (18) and its limit.
