# Determinant correction and rational central scalars

Let $m=r-1+2rc$. For the number field cover with the specified local
Hilbert symbol data, `kpTraceRationalCentralScalars_eq` identifies the
rational scalars lifting to the adelic center with the subgroup of $a$
such that $a^m$ is an $n$-th power in the number field. This calculation
uses the local center formula in `CoverCenter` and Kummer descent in
`LocalGlobalUnitPowers`.

Indeed, a central lift is good. Its image in a finite twisted cover is
good by `exists_good_twisted_of_good` and projects to a scalar, so it is
central there. The torus pairing on a constant tuple evaluates on a
single coordinate by pairing $a^m$ against that coordinate. The Hilbert
pairing radical therefore makes $a^m$ a local $n$-th power. Transporting
these powers to the adic completions gives the hypothesis of
`exists_pow_eq_of_eventually_pow`. The reverse inclusion is
`kpTraceCentralScalars_le_rational`.

For a matrix $g$ put $d=\det(g)^{2c+1}$. The function `kpTraceRationalNormalize`
returns $d^{-1}g$. Under `KPGoodRegularSupportStatement`,
`good_rational_iff_normalize_pow` gives the following reformulation of the
good-class calculation of Flicker and Kazhdan, *Metaplectic correspondence*
(1986), §3. For regular elliptic $g$, its rational lift is good exactly
when $d^{-1}g$ is an $n$-th power over the number field. In the forward
direction `good_rational_iff_central_mul_pow` supplies a factorization,
and the scalar calculation above permits the determinant correction of
`KPTraceCentralPowerDescent`. Conversely the determinant of an $n$-th
root of the normalized matrix gives the scalar power condition on $d$.
Multiplication by a scalar preserves regular ellipticity, so the resulting
factorization gives goodness.
