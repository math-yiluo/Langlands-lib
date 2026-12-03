# Integrability of discriminant-weighted square-integrable coefficients

`squareIntegrableCoefficientDiscriminantIntegrability` proves
`SquareIntegrableCoefficientDiscriminantIntegrabilityStatement.{u, uW}` with
independent universes for the field and the representation carrier. For each
Borel Haar measure on \(\mathrm{GL}_n(F)\), the absolute value of a coefficient
formed from a vector and a smooth linear functional of a representation
square-integrable modulo the center, multiplied by \(|D(g)|^{-1/2}\), is
integrable on \(0 \le \operatorname{ord}_F(\det g) < n\). Here \(F\) is a
nonarchimedean local field of characteristic zero, \(|D(g)|\) uses the
residue-normalized absolute value, and the weight is zero when \(D(g)=0\).

The proof applies `squareIntegrableCoefficientDiscriminantIntegrability_of_orbitalLogBound`
to `generalLinearSchwartzOrbitalLogBound`. The latter bounds the
discriminant-normalized orbital integrals of a decaying Harish-Chandra
majorant on each rational maximal torus by a power of
\(1+|\log|D(t)||\). The theorem
`generalLinearSchwartzDiscriminantIntegrability_of_orbitalLogBound`
absorbs that power using integrability on the torus with additional height
decay. The ordinary Weyl integration formula then gives integrability of
the majorant times \(|D(g)|^{-1/2}\) on the determinant window.

The theorem `squareIntegrableCoefficientDiscriminantIntegrabilityReduction`
uses rapid decay on the common norm kernel to bound the absolute coefficient
by a multiple of that majorant on each determinant shell. Translating from
order zero to each of the finitely many shells preserves the bound up to
a shell-dependent constant. Measurability and domination give the required
integrability. At \(n=0\) the window is empty.

## Sources

Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a
reductive p-adic group* (1991), Corollaries 2 and 3 to Theorem 2, printed
p. 106 (PDF p. 117), obtains the majorant by applying Weyl integration to
a uniform orbital bound. The proof here uses the orbital bound with a
logarithmic loss and integrates that loss on the tori. Literature ID
`provided-698170812a35ff43dbc4156af9f67a8384f95d97d5836529575e646643af617b`,
SHA-256 `c5cb36139e9cf3ed29fe1338a45488236cc69abdc4806d5ba2180456faba08ba`.

The rapid decay input is the rational form of Corollaire III.1.2 in
J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques*
(2003), printed p. 263 (PDF p. 29). Literature ID
`waldspurger-2003-plancherel`,
SHA-256 `4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.
