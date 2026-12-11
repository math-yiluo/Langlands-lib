# Reduction of the open-chamber opposite intertwiner

`TemperedOppositeIntertwiningReductionStatement R` asserts that
`TemperedOppositeIntertwiningStatement R` (module
`TemperedOppositeIntertwiningStatement`) follows from four inputs:

- `InductionBasicStatement`: in particular, normalized induction from
  irreducible unitary inducing data is admissible (Knapp 1986, Proposition 8.4,
  printed p. 207);
- `OppositeRadicalConjugationStatement R`: conjugation by \(z\in Z_G(A)\) moves
  Haar measure on \(\overline N\) by the factor \(e^{-2\rho(H(z))}\) (Wallach 1988,
  §5.3.3, printed p. 146);
- `OppositeRadicalXiMajorantStatement R`: for \(\eta\) in the open positive
  chamber, \(e^{-(\eta+\rho)(H_P(g\bar n))}\Xi_M(m_P(g\bar n))\) has an integrable
  majorant on \(\overline N\), uniformly for \(g\) in compact sets
  (Borel–Wallach 2000, IV.4.2, printed p. 84; Wallach 1988, Theorem 4.5.6,
  printed p. 129);
- `TemperedOppositeNonvanishingStatement R`: one scalar integral
  \(\int_{\overline N}\langle z,F(\bar n)\rangle\,d\bar n\) with \(F\) \(K\)-finite and \(z\)
  \(K\cap M\)-finite is nonzero (Wallach 1988, Lemma 5.3.1(2), printed
  pp. 144–145).

The universe parameters of `InductionBasicStatement`,
`TemperedOppositeNonvanishingStatement` and the conclusion are the same
`u`, `v`, `w`.

## Origin

This is the route of Wallach, *Real Reductive Groups I* (1988), §§5.3.1–5.3.4,
printed pp. 144–146, and of Borel–Wallach 2000, IV.4.2–4.4, printed pp. 83–84.
Tempered matrix-coefficient decay bounds \(|\langle z,F(g\bar n)\rangle|\) by a
multiple of the majorant, so the scalar integrals converge absolutely. For a
fixed \(K\)-finite vector the values of the scalar integrals at \(k\in K\) are
given by pairing with one vector of the inducing space (Wallach 1988, Lemma
5.3.2 and §5.3.3, printed p. 145),
the conjugation modulus gives the covariance of the resulting function on \(G\)
for the opposite parabolic, and the nonvanishing input makes the intertwiner
nonzero.

This file states the implication and does not prove it.
