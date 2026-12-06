# Pseudo-coefficients with known elliptic orbital integrals, proof

Lean module `Langlands.BaseChange.EllipticOrbitalPseudoCoefficientExistenceProof`.

The theorem `ellipticOrbitalPseudoCoefficientExistence` proves
`EllipticOrbitalPseudoCoefficientExistenceStatement.{u, uV}` (module
`Langlands.BaseChange.EllipticOrbitalPseudoCoefficientExistenceStatement`), with independent
universes `u` for the field and `uV` for the representation spaces. Let `F` be a
nonarchimedean local field of characteristic zero, let `0 < n`, and let `π` be an irreducible
admissible square-integrable representation of `G = GL_n(F)` with central character `χ`. For
every Haar measure `μ` on `G` there is a Schwartz–Bruhat function `f` that is a
pseudo-coefficient of `π` relative to `μ` and has the following property. For every Haar
measure `μZ` on the centre `Z`, every regular elliptic `γ`, every left and right invariant Haar
measure `μγ` on the centralizer `G_γ`, every measure `νγ` on `G_γ \ G` compatible with `μ` and
`μγ`, and every value `θ` of the character of `π` at `γ`, there is a real `c > 0` with

`∫_Z χ(z) O_γ(f(z ·)) dμZ(z) = c · conj θ`,

where `O_γ = orbitalIntegral γ νγ`. In the proof, `c = m⁻¹`, where `m > 0` is the total mass of
the compact quotient `(Z ∩ G_γ) \ G_γ` of the centralizer by the centre, for the measure
compatible with `μγ` and the transport of `μZ` to `Z ∩ G_γ` (see
`exists_mass_mul_centralOrbitalIntegral_eq` in `Langlands.BaseChange.EllipticCentralOrbitalConversion`).
It depends on `γ`, `μZ` and `μγ` but not on `f`.

## The proof

The theorem applies `ellipticOrbitalPseudoCoefficientExistence_of_trace_of_expansion` (module
`Langlands.BaseChange.EllipticOrbitalPseudoCoefficientExistenceReduction`) to two proved
theorems of the Library:

- `ellipticCoefficientTrace` (module `Langlands.BaseChange.EllipticCoefficientTraceProof`),
  which proves `EllipticCoefficientTraceStatement.{u, uV}`, the elliptic part of the trace of a
  square-integrable matrix coefficient;
- `ellipticSupportedOrbitalCharacterExpansion` (module
  `Langlands.BaseChange.EllipticSupportedOrbitalCharacterExpansionProof`), which proves
  `EllipticSupportedOrbitalCharacterExpansionStatement.{u, uV}`, the expansion of the
  orbital integrals of a test function supported in the regular elliptic set in conjugated
  discrete series characters.

The reduction itself supplies the two remaining inputs, the proved `twistedTracePaleyWiener`
and `ellipticOrbitalCoefficient`. Its paired Markdown describes the argument: a
pseudo-coefficient whose trace vanishes on proper parabolic inductions, the vanishing of its
orbital integrals off the elliptic set, the choice of compatible measures, the computation of
its central orbital average at a regular elliptic element through the helper modules listed
there, and the conversion of that average into the central-average orbital integral of the
statement.

The proof does not use `EllipticPseudoCoefficientOrbitalStatement`,
`DeterminantSliceEllipticOrbitalCharacterStatement`,
`DeterminantSliceEllipticNonvanishingStatement`,
`DeterminantSlicePseudoCoefficientExistenceStatement`,
`CuspidalPseudoCoefficientExistenceStatement` or
`GeneralLinearDiscreteSeriesSelectionTestStatement`. None of these names occurs in the
modules imported, directly or indirectly, by the two theorems above. The dependency runs the
other way. The statement's Markdown explains how fixed-central-character density (HL II.5.14,
Corollaire 1, printed p. 115) transfers the identity for the witness `f` of the present
statement to the other pseudo-coefficients of `π`. Restricting that consequence to
pseudo-coefficients `f'` with `OrbitalIntegralsVanishOffElliptic μ ⇑f'` gives
`EllipticPseudoCoefficientOrbitalStatement`. The Library's
`determinantSliceEllipticOrbitalCharacter_reduction` (module
`Langlands.BaseChange.DeterminantSliceEllipticOrbitalCharacterReduction`) applies
`EllipticPseudoCoefficientOrbitalStatement`, with the vanishing of orbital integrals off the
elliptic set supplied by proper-induced vanishing (`ProperInducedVanishingOrbitalStatement`).

## Sources

Henniart–Lemaire, *Changement de base et induction automorphe pour `GL_n` en caractéristique
non nulle*, Mém. SMF 124 (2011), DOI 10.24033/msmf.436, at `E = F`, `σ = 1`: II.5.13
(existence of pseudo-coefficients, printed pp. 113–114), II.5.14, Proposition 2 (2) (their
ellipticity, printed pp. 115–117) and II.4.10, Lemme 1 (the simple local trace formula for
elliptic functions, printed p. 93). Kazhdan, *Cuspidal geometry of p-adic groups*, J. Analyse
Math. 47 (1986), Theorem K (printed p. 7), is the compact-centre analogue (§1.1 there assumes
the centre compact). Its part (b) prints `∫_G h(g⁻¹ x g) dg = Θ_π(x)`, without complex
conjugation; the conjugation `conj θ` in the present identity follows Henniart–Lemaire II.4.10,
Lemme 1.
The Lean route differs from these sources in its last step; the Markdown of
`Langlands.BaseChange.EllipticOrbitalPseudoCoefficientExistenceReduction` and of
`Langlands.BaseChange.EllipticPseudoCoefficientCentralAverage` explains how.
