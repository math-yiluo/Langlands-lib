# Pseudo-coefficients with known elliptic orbital integrals: a reduction

The module `Langlands.BaseChange.EllipticOrbitalPseudoCoefficientExistenceReduction` proves
that `EllipticOrbitalPseudoCoefficientExistenceStatement` (module
`Langlands.BaseChange.EllipticOrbitalPseudoCoefficientExistenceStatement`) follows from four
statements of the Library, and, since two of them are proved in the Library, from the other
two.

## Statement

`ellipticOrbitalPseudoCoefficientExistence_of_statements`: the hypotheses

- `TwistedTracePaleyWienerStatement.{u, u, uV}` (module
  `Langlands.BaseChange.TwistedPaleyWienerStatement`), the twisted trace Paley–Wiener theorem,
- `EllipticOrbitalCoefficientStatement.{u, uV}`, the orbital integrals of a square-integrable
  matrix coefficient at the regular elliptic elements (Clozel 1991, Proposition 5 (ii), printed p. 108),
- `EllipticCoefficientTraceStatement.{u, uV}`, the elliptic part of the trace of a
  square-integrable matrix coefficient, and
- `EllipticSupportedOrbitalCharacterExpansionStatement.{u, uV}`, the expansion of the orbital
  integrals of a test function supported in the regular elliptic set in discrete series
  characters (Henniart–Lemaire 2011, II.4.10, Lemme 1),

imply `EllipticOrbitalPseudoCoefficientExistenceStatement.{u, uV}`: for a nonarchimedean local
field `F` of characteristic zero, `0 < n`, an irreducible admissible square-integrable
representation `π` of `G = GL_n(F)` with central character `χ` and a Haar measure `μ` on `G`,
there is a Schwartz–Bruhat function `f` that is a pseudo-coefficient of `π` relative to `μ`
and such that for every Haar measure `μZ` on the centre `Z`, every regular elliptic `γ`, every
left and right invariant Haar measure `μγ` on the centralizer `G_γ`, every measure `νγ` on
`G_γ \ G` compatible with `μ` and `μγ`, and every value `θ` of the character of `π` at `γ`,
there is a real `c > 0` with

`∫_Z χ(z) O_γ(f(z ·)) dμZ(z) = c · conj θ`,

where `O_γ = orbitalIntegral γ νγ`.

`ellipticOrbitalPseudoCoefficientExistence_of_trace_of_expansion`: the two hypotheses
`EllipticCoefficientTraceStatement.{u, uV}` and
`EllipticSupportedOrbitalCharacterExpansionStatement.{u, uV}` imply
`EllipticOrbitalPseudoCoefficientExistenceStatement.{u, uV}`. It is the theorem above with the
first two hypotheses supplied by the proved theorems `twistedTracePaleyWiener` (module
`Langlands.BaseChange.TwistedTracePaleyWiener`, at the universe parameters `{u, u, uV}`) and
`ellipticOrbitalCoefficient` (module `Langlands.BaseChange.EllipticOrbitalCoefficientProof`).

## Proof

1. *The pseudo-coefficient.* `exists_pseudoCoefficient_properInducedCharacter_eq_zero` (module
   `Langlands.BaseChange.CuspidalPseudoCoefficientExistenceReduction`), which uses only
   `TwistedTracePaleyWienerStatement`, gives a pseudo-coefficient `f` of `π` relative to `μ`
   whose trace vanishes on every representation parabolically induced from an irreducible
   admissible representation of a proper standard Levi subgroup.
2. *Its orbital integrals vanish off the elliptic set.*
   `orbitalIntegralsVanishOffElliptic_of_properInducedVanishing` (module
   `Langlands.BaseChange.ProperInducedVanishingOrbitalUntwisted`), applied with the proved
   `properInducedVanishingOrbital` and the vanishing of step 1 restricted to irreducible
   inductions, gives `OrbitalIntegralsVanishOffElliptic μ f`.
3. *Measures.* Fix `μZ`, `γ`, `μγ`, `νγ` and `θ`. The centre `Z` is closed
   (`isClosed_center`, module `Langlands.BaseChange.CentralQuotientUnfolding`), hence locally
   compact and second countable. The Haar measure `μ` is right invariant
   (`generalLinear_haar_rightInvariant`), and `μZ` is right invariant because `Z` is
   commutative. Both are regular, so Weil's theorem `compatibleMeasureExists` gives a measure
   `νZ` on `Z \ G` compatible with `μ` and `μZ`. Its image `μ̄` on `G / Z` under the inversion
   homeomorphism is a Haar measure (`IsCompatible.isHaarMeasure_map_quotientInversion`) and is
   inversion invariant (`centralQuotient_isInvInvariant`).
4. *The central orbital average.* The central character `χ` has open kernel
   (`centralCharacter_unitary_of_isSquareIntegrable`, module
   `Langlands.BaseChange.CentralCharacterTwist`), hence is continuous
   (`continuous_centralCharacter_of_isOpen_ker`). By
   `centralOrbitalAverage_eq_star_of_isPseudoCoefficient` (module
   `Langlands.BaseChange.EllipticPseudoCoefficientCentralAverage`), applied to the second to
   fourth hypotheses and to the proved local constancy of orbital integrals modulo the centre
   near a regular elliptic element (`ellipticHeckeOrbitalLocalConstancy`, module
   `Langlands.BaseChange.EllipticHeckeOrbitalLocalConstancyProof`),
   `centralOrbitalAverage χ μZ μ̄ f γ = conj θ`.
5. *Conversion.* `exists_mass_mul_centralOrbitalIntegral_eq` (module
   `Langlands.BaseChange.EllipticCentralOrbitalConversion`) gives a real `m > 0` with
   `m · ∫_Z χ(z) O_γ(f(z ·)) dμZ(z) = centralOrbitalAverage χ μZ μ̄ f γ`. Hence the statement
   holds with `c = m⁻¹`.

## Sources

The route is that of Henniart–Lemaire, *Changement de base et induction automorphe pour `GL_n`
en caractéristique non nulle*, Mém. SMF 124 (2011), DOI 10.24033/msmf.436, source ID
`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, at `E = F`,
`σ = 1`: existence of pseudo-coefficients (II.5.13, Définition and Proposition, printed
pp. 113–114), their ellipticity (II.5.14, Proposition 2 (2), stated on printed p. 115, proof on
printed pp. 116–117), and the simple local trace formula for elliptic functions (II.4.10,
Lemme 1, printed p. 93), which gives the values of the elliptic orbital integrals of a
pseudo-coefficient. Kazhdan, *Cuspidal geometry of p-adic groups*, J. Analyse Math. 47
(1986), Theorem K (printed p. 7), source ID `kazhdan-1986-cuspidal-geometry`, is the
compact-centre analogue (§1.1 there assumes the centre compact). Its part (b) prints
`∫_G h(g⁻¹ x g) dg = Θ_π(x)`, without complex conjugation; the conjugation `conj θ` here
follows Henniart–Lemaire II.4.10, Lemme 1. Step 4 replaces the use of II.4.10, Lemme 1, for the
pseudo-coefficient itself by the expansion of a characteristic function of a small compact
open subset of the regular elliptic set together with elliptic character orthogonality; see the
Markdown of `Langlands.BaseChange.EllipticPseudoCoefficientCentralAverage`.
