# Unramified sections of the genuine principal series

For a nonarchimedean local field \(F\), positive rank \(r\), and exponent
\(n\) nonzero in \(F\), the cover has coefficient group \(\mu_n(F)\)
and a supplied local splitting. The actual principal series
of \(P\) is the normalized Borel induction of its genuine covered-torus
representation. In the covered torus, the latter is induced from the
continuous character of the maximal commutative subgroup. The topology
of the cover and its subgroups is the one from the supplied splitting.
The twist of \(P\) uses the same faithful coefficient character.

For diagonal parameters \(z\in(\mathbb C^\times)^r\), write \(P_z\) for
`P.unramifiedTwist`, \(\chi_z\) for `kpUnramifiedTorusCharacter` and
\(\Omega_z\) for `kpUnramifiedMultiplier`. The last is the Iwasawa
multiplier on the projection to the linear group. The chosen uniformizing
element determines its exponents. The linear map on the two-stage
functions is
\[
 S_z(f)(x)(t)=\Omega_z(x)\chi_z(t) f(x)(t).
\]

The inner multiplication is the smooth induction twist equivalence on
the covered torus. It intertwines the torus representation twisted by
\(\chi_z\) with the induction from the product inducing character. The
outer covariance follows from the Iwasawa multiplier's left diagonal
and unipotent laws and from this inner equivariance. The normalized
half modulus is the same in both covariance equations. Right
invariance under the preimage of the integral subgroup lets one
intersect it with the original vector's open stabilizer. Multiplication
by the reciprocal Iwasawa factor and application of the inverse inner
equivalence give the inverse linear map. At the inner identity the inner
character equals one, so the scalar value of \(S_z(f)\) at \(x\) is
\(\Omega_z(x)f(x)\) in the scalar model. The same right invariance of
the multiplier proves that the equivalence commutes with the action of
the full integral preimage.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984). See §I.1, pp. 57–58 (PDF pp. 24–25), for induction in stages and
§I.2, p. 62 (PDF p. 29), for the functions \(f_s=\Omega_s f\).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
