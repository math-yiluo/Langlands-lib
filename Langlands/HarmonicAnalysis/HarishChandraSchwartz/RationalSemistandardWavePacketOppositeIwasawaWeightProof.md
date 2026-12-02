# Height comparison and an integrable majorant on an opposite radical

The theorems are in `Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing`.
They use the height \(\sigma=\texttt{rationalHeight}\ \rho\) of the supplied closed
matrix representation. For a semistandard presentation \(r\), write \(M'\) for
its Levi, \(U'\) for its radical, and \(\bar P'\) for the parabolic of the
inverse cocharacter, with radical \(\bar U'\).

## `oppositeIwasawa_modulusHeightComparison`

For \(u\in U'\), \(z\in M'\), \(n\in\bar U'\), and \(k\in K\) with \(u=znk\),
the theorem gives constants \(C_0\in\mathbb R\) and \(C_1,C_2,C_3>0\) such that
\[
C_1(1+\sigma(u))\le C_0-\log\delta_{\bar P'}(z)
\le C_2(1+\sigma(z))\le C_3(1+\sigma(u)).
\]
The constants are uniform in the factorization. The modulus in Lean is
`Jacquet.dynamicParabolicModulus`, the Haar scaling on \(\bar U'\). This is the
factorization form of Waldspurger's Lemma II.3.4 on printed pp. 256–257, using the
semistandard convention of the remark on p. 263.

The proof takes a generic cocharacter refining the inverse cocharacter of \(r\)
and expresses \(\bar P'\) as a standard parabolic in that chamber. The compact
trace for the Levi of the zero cocharacter gives the ambient Iwasawa pair.
`IsIwasawaPair.rationalChangeMinimal` changes its chamber, and the special
compact's parabolic splitting gives the Levi Iwasawa pair. Write
\(\phi_G\) and \(\phi_{M'}\) for the two minimal Iwasawa weights in this chamber.
The factorization of the minimal modulus in `rationalLeviData` gives
\(\phi_G(znk)=\delta_{\bar P'}(z)^{1/2}\phi_{M'}(z)\).

The probability average of \(\phi_{M'}(az)^2\) over \(a\in K\cap M'\) is one.
The proof applies `compactAverage_mul_right` to the squared weight using
unimodularity of the Levi and its minimal-parabolic covariance. Continuity and
compactness give elements where the squared weight is at least one and at most
one, respectively.

- For the lower bound, take \(a\) where the squared weight is at least one.
  Conjugating \(u\) by \(a\) preserves \(U'\) and gives the Levi factor \(az\).
  The parabolic modulus is trivial on \(K\cap M'\), so
  \(\phi_G(aua^{-1})\ge\delta_{\bar P'}(z)^{1/2}\).
  `rationalOppositeModulusLevelData` bounds the height of the conjugate by a
  constant minus twice the logarithm of its ambient weight. Subadditivity of
  \(\sigma\) and its boundedness on \(K\) transfer this to the height of \(u\).
- For the middle bound, take \(a\) where the squared weight is at most one.
  A Levi Iwasawa factorization of \(az\) has minimal-parabolic factor \(p\).
  Its ambient minimal modulus is the product of \(\delta_{\bar P'}(z)\) and the
  Levi minimal modulus of \(p\), which is at most one. The ambient minimal
  modulus is the absolute value of the eigenvalue on the top exterior line
  of the Lie algebra of the minimal radical. The inverse matrix norm bounds
  the inverse eigenvalue, and `rationalMatrixNormComparison` then bounds the
  negative logarithm of the minimal modulus by an affine function of
  \(\sigma(p)\). The compact factors give \(\sigma(p)\le \sigma(z)+2B\) for
  a uniform height bound \(B\) on \(K\).
- For the upper bound, `rationalLeviSigmaBound` estimates \(\sigma(z)\) by a
  constant times \(1+\sigma(u)\).

The standard modulus is transported to the given inverse cocharacter by
equality of the rational radicals and `Jacquet.closedRestrictCharacter_congr`.

## `oppositeIwasawaLeviWeightIntegrability`

This theorem proves `OppositeIwasawaLeviWeightIntegrabilityStatement` in
[`RationalSemistandardWavePacketWeakIntegrabilityInputs.md`](RationalSemistandardWavePacketWeakIntegrabilityInputs.md).
It supplies one decay exponent \(e\) for all translating elements \(m\in M'\)
and an integrable function of \(u\) for each \(m\). The bound holds for every
factorization \(u=znk\) in the statement.

In the chamber above, `rationalUnipotentWeightIntegrability` gives integrability
of \(\phi_G(u)(1+\sigma(u))^{-d}\) for some \(d\), using the Haar measure
`subgroupCompactOpenHaar` on \(U'\). Continuity and nonnegativity convert the
finite nonnegative integral into real integrability. This is the use of
Waldspurger's Lemma II.4.2.

On the supplied Levi model, `rationalXiGlobalUpperBound` bounds
\(\Xi^{M'}(z)\) by \(C\phi_{M'}(z)(1+\sigma(z))^D\).
The proof transports this estimate using the model's point homeomorphism,
changes the minimal parabolic in the spherical function, matches the minimal
moduli by their Haar modular characters, and identifies the model height with
\(\sigma\) by restriction. The spherical translation bound of Lemma II.1.2
gives \(\Xi^{M'}(mz)\le A_m\Xi^{M'}(z)\). The height translation bound
controls the change from \(z\) to \(mz\) in the decay factor by a constant
depending on \(m\) and \(e\).

With \(e=D+d\), the net height factor at \(z\) is \((1+\sigma(z))^{-d}\).
The first two inequalities of `oppositeIwasawa_modulusHeightComparison` bound
it by \((C_2/C_1)^d(1+\sigma(u))^{-d}\). Multiplication by the half modulus
then combines the Levi weight with that modulus to give \(\phi_G(u)\).
The majorant is a constant multiple of \(\phi_G(u)(1+\sigma(u))^{-d}\), so it
depends on \(u\) alone. This implements the integrability step of Lemma II.4.3
used on p. 310 in Proposition VI.4.1(ii).

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), Lemma II.1.2
(p. 251), Lemma II.3.4 (pp. 256–257), Lemmas II.4.2 and II.4.3 (pp. 261–262),
and the semistandard remark on p. 263.
[DOI 10.1017/S1474748003000082](https://doi.org/10.1017/S1474748003000082)
