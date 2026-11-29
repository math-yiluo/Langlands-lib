# Finiteness of constant terms under the positive split component

`Langlands.Global.constantTermSplitComponentFiniteness` proves
`ConstantTermSplitComponentFinitenessStatement.{u}`. For parabolics
\(P = MU \supseteq P' = M'U'\) as in the statement, the left translates of the
constant term \(\psi = C_{U'}\phi\) by the positive split component of \(M'\)
span a finite-dimensional complex vector space.

## Proof

`parabolicLeviCenterRestriction` supplies a finite map of the actual archimedean
enveloping centers compatible with restriction to the Levi. The theorem
`arithmeticHarishChandraFiniteness_of_leviCenterRestriction` uses this input to
deduce fixed-data finiteness on the arithmetic quotients. The theorem
`parabolicHarishChandraFiniteness_of_arithmetic_and_center` combines these two
results to prove `ParabolicHarishChandraFinitenessStatement` by sampling finitely
many Levi restrictions.

`constantTermSplitComponentFiniteness_of_parabolicHarishChandraFiniteness` applies
that bound to the quotient \(U'(\mathbb A)M'(F)\backslash G(\mathbb A)\), on which
\(\psi\) is automorphic. Every translate \(g\mapsto\psi(xg)\) for \(x\) in the
positive split component is again automorphic on this quotient. The same open
finite level fixes every translate, and the same cofinite center ideal
annihilates their archimedean slices. The right compact profile
\(k\mapsto\psi(xgk)\) belongs to the common finite-dimensional space of profiles
of \(\psi\), since it is the profile at \(xg\). The parabolic finiteness theorem
bounds the span of all forms with these data, so it bounds the span of the
translates.

## Provenance

Mœglin–Waldspurger I.2.17 uses the finite transfer of centers and extends
Harish-Chandra finiteness to the parabolic quotient. The local finiteness of
translation on the positive split component enters their exponent decomposition
in I.3.2. Bernstein–Lapid use this decomposition in (6.3) and apply it to constant
terms in §8.5. The modulus factor in their action (6.2) rescales each translate
by a nonzero scalar and therefore preserves its span.

- C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series*
  (1995), I.2.17, printed pp. 37–38. `moeglin-waldspurger-1995-growth-and-constant-terms`,
  SHA-256 `296dcb3e7170bb0c2689cf0c79136a43cd86976df2b4c51f027cf9365f7fe988`.
- C. Mœglin and J.-L. Waldspurger, same volume, I.3.2, printed pp. 41–43.
  `moeglin-waldspurger-1995-cuspidal-components`,
  SHA-256 `ce20e97e0e7b5008124763a26598dd024c66c926069ca07e92aa24afe91999f1`.
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*
  (2024), §6.2, printed pp. 200–201, and §8.5, printed p. 224.
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`,
  SHA-256 `6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`.
