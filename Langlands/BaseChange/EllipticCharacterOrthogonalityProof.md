# Elliptic character orthogonality for `GL_n`

`Langlands.BaseChange.ellipticCharacterOrthogonality` proves
`EllipticCharacterOrthogonalityStatement`. For a characteristic-zero nonarchimedean local
field \(F\) and \(n>0\), put \(G=\mathrm{GL}_n(F)\) and let \(Z\) be its center. There is one
measure \(\nu\) on the Borel quotient \(G/Z\) for the elliptic character pairing. For any two
irreducible square-integrable representations \(\rho\) and \(\pi\) with the same unitary
central character, the zero extension of \(\Theta_\rho\overline{\Theta_\pi}\) from the
regular elliptic set descends to a \(\nu\)-integrable function \(p\) on \(G/Z\). Its integral
is \(1\) if \(\rho\) and \(\pi\) are equivalent and \(0\) otherwise. The field and
representation carrier universes are independent.

## Proof

The Lean theorem applies `ellipticCharacterOrthogonalityReduction` to
`ellipticOrbitalCoefficient`, `ellipticWeylIntegration`, and `ellipticCoefficientTrace`.
The reduction chooses \(\nu\) by elliptic Weyl integration before introducing either
representation. Write \(\mu\) for its auxiliary quotient Haar measure. For the formal
degree \(d\) of \(\pi\) relative to \(\mu\), the reduction takes a vector \(v\) and a smooth
functional \(\ell\) with \(\ell(v)=1\). The trace identity evaluates the \(\mu\)-integral of
the elliptic restriction of \(\Theta_\rho\,\overline{\ell(\pi(\,\cdot\,)v)}\), denoted by
\(\Phi\) on the quotient. That integral is \(d^{-1}\) for equivalent representations and
\(0\) otherwise.

The orbital coefficient identity expresses \(p(x)\) as \(d\) times the \(\mu\)-integral of
\(\Phi(gxg^{-1})\) over \(g\in G/Z\). Weyl integration applied to \(\lvert\Phi\rvert\) gives
an integrable bound for this expression. Applied to \(\Phi\) itself, Weyl integration gives
\(\int p\,d\nu=d\int\Phi\,d\mu\). The trace evaluation yields the claimed values.

## Source

Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a reductive p-adic
group*, in *Harmonic Analysis on Reductive Groups*, Progress in Mathematics 101,
Birkhäuser (1991), Theorem 3 and its proof, printed pp. 110–111 (PDF pp. 121–122).
The argument combines the character trace formula (3.1) with Proposition 5 and elliptic
Weyl integration. The Lean proof uses the \(GL_n\) quotient versions of these identities as
implemented in the three input theorems.
