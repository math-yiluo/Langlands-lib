# The scalar opposite integral is nonzero, given the Harish-Chandra majorant

`TemperedOppositeNonvanishingReductionStatement R` asserts that
`OppositeRadicalXiMajorantStatement R` implies
`TemperedOppositeNonvanishingStatement R`, at the universes `u`, `v`, `w` of the
latter.

- `OppositeRadicalXiMajorantStatement R`: for \(G\) of inner type and \(\eta\) in
  the open positive chamber,
  \(e^{-(\eta+\rho)(H_P(g\bar n))}\,\Xi_M(m_P(g\bar n))\) has a Haar-integrable
  majorant on the opposite unipotent radical \(\overline N\), uniformly for \(g\)
  in a compact set (Borel–Wallach 2000, IV.4.2, printed p. 84; Wallach 1988,
  Theorem 4.5.6, printed p. 129).
- `TemperedOppositeNonvanishingStatement R`: for \(G\) of inner type, open-chamber
  Langlands data \((P,\sigma,\nu)\) and a Haar measure \(\mu\) on \(\overline N\),
  some smooth vector \(F\) of the normalized induction whose class is
  \(K\)-finite and some \(K\cap M\)-finite vector \(z\) of the inducing space have
  \(\int_{\overline N}\langle z,F(\bar n)\rangle\,d\mu(\bar n)\neq 0\).

## Origin

Wallach, *Real Reductive Groups I* (1988), Lemma 5.3.1, printed pp. 144–145,
proves the nonvanishing (part (2)) after the convergence and continuity of the
functional \(f\mapsto\int_{\overline N}\langle f(\bar n),w\rangle\,d\bar n\)
(part (1)), which rest on the convergence of
\(\int_{\overline N}a(\bar n)^{-(\eta+\rho)}\,\Xi_M(m(\bar n))\,d\bar n\) for
\(\eta\) in the open chamber (Theorem 4.5.6, printed p. 129). Borel and Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, second edition (2000), IV.4.2 and IV.4.4(2), printed p. 84, follow the
same order. The majorant enters through the bound of tempered matrix
coefficients \(|\langle z,F(g\bar n)\rangle|\) by a multiple of the majorant,
which makes the scalar integrals absolutely convergent.

This file states the implication and does not prove it.
