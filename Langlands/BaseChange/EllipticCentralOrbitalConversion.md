# Central orbital averages as `χ`-weighted orbital integrals

The module `Langlands.BaseChange.EllipticCentralOrbitalConversion` relates, at a regular
elliptic element `γ` of `G = GL_n(F)` (`F` a non-archimedean local field, `0 < n`), the central
orbital average

`centralOrbitalAverage χ μZ μ̄ f γ = ∫_{G/Z} ∫_Z χ(z) f(z · out q · γ · (out q)⁻¹) dμZ dμ̄`

(module `Langlands.BaseChange.CentralCharacterTwist`) to the ordinary orbital integrals
`O_γ(φ) = orbitalIntegral γ νγ φ` (module `Langlands.BaseChange.OrbitalIntegral`) of the
central translates `φ_z(x) = f(z x)` of `f`. Here `Z` is the centre of `G`, `G_γ` is the
centralizer `glCentralizer γ` and `out q` is the chosen representative of a coset `q ∈ G / Z`.

## Statements

- `center_le_glCentralizer`: `Z ≤ G_γ` for every `γ`.
- `compactSpace_centerQuotient_glCentralizer`: for `0 < n` and `γ` regular elliptic, the
  quotient `(Z ∩ G_γ) \ G_γ` (as `LeftQuotient` of `Z.subgroupOf G_γ`) is compact.
- `exists_mass_mul_centralOrbitalIntegral_eq`: let `0 < n`, let `G` and `G / Z` carry their
  Borel σ-algebras, `μ` be a Haar measure on `G`, `μZ` a left and right invariant Haar measure on
  `Z`, and `νZ` a measure on `Z \ G` compatible with `μ` and `μZ` (`IsCompatible`) whose image
  `μ̄` on `G / Z` under the inversion homeomorphism `quotientInversion` is inversion
  invariant. Let `χ` be a character of `Z` continuous as a function `Z → ℂ`, and `f : G → ℂ`
  continuous with compact support. For a regular elliptic `γ`, a left and right invariant Haar
  measure `μγ` on `G_γ` and a measure `νγ` on `G_γ \ G` compatible with `μ` and `μγ`, there is
  a real `m > 0` with

  `m · ∫_Z χ(z) O_γ(φ_z) dμZ(z) = centralOrbitalAverage χ μZ μ̄ f γ`.

  The number `m` is the total mass of `(Z ∩ G_γ) \ G_γ` for the measure compatible with `μγ`
  and the transport of `μZ` to `Z ∩ G_γ`; it depends on `γ`, `μZ` and `μγ` but not on `f`
  or `χ`.

## Proofs

`Z ≤ G_γ` because the centralizer of `{γ}` contains the centre
(`glCentralizer_eq_centralizer`, `Subgroup.center_le_centralizer`). The proofs below use that
`G_γ` is closed in `G`, which is the Library's `isClosed_glCentralizer` (module
`Langlands.BaseChange.SplitMatchingQuotient`).

For compactness, `exists_isCompact_scalar_mul_glCentralizer` (module
`Langlands.BaseChange.EllipticTorusWindowVolume`) gives a compact `K ⊆ G_γ` with
`G_γ = Z · K`; hence `K` maps onto `(Z ∩ G_γ) \ G_γ`
(`Induction.compactSpace_leftQuotient_of_compact_representatives`).

For the main statement, transport `μZ` along the topological group isomorphism
`Z ∩ G_γ ≃ Z` (`subgroupOfContinuousMulEquiv`) to a Haar measure `ζ` on `Z ∩ G_γ`, left and
right invariant, and take a measure `νZH` on `(Z ∩ G_γ) \ G_γ` compatible with `μγ` and `ζ`
(`compatibleMeasureExists`). It is nonzero and, the quotient being compact, finite; set
`m = νZH(univ) > 0`. For each `z ∈ Z`, `integral_centerQuotient_eq_mass_mul_orbitalIntegral`
(module `Langlands.Analysis.Local.CentralQuotientOrbitalIntegral`) applied to `φ_z` and to
`b(q) = f(z · centralConj γ q⁻¹)`, where `centralConj γ [t] = t γ t⁻¹` (module
`Langlands.BaseChange.EllipticCentralOrbitalFubini`), gives
`∫_{G/Z} f(z · centralConj γ q⁻¹) dμ̄ = m · O_γ(φ_z)`, and the inversion invariance of `μ̄`
removes the inverse. Finally `centralOrbitalAverage_eq_integral_center` (same module) writes
the central orbital average as `∫_Z χ(z) ∫_{G/Z} f(z · out q · γ · (out q)⁻¹) dμ̄ dμZ`, and
the two sides agree pointwise in `z` after multiplying by `m`.

## Sources

Henniart–Lemaire, *Changement de base et induction automorphe pour `GL_n` en caractéristique
non nulle*, Mém. SMF 124 (2011), DOI 10.24033/msmf.436, source ID
`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, at `E = F`: II.4.10 (printed p. 93) notes that `Z \ G_γ` is compact for regular elliptic
`γ` and normalizes the orbital integral on functions transforming under the centre as
`Λ(f, γ) = ∫_{Z \ G} f(g⁻¹ γ g) dḡ`. The comparison here, with the volume of the compact
quotient `(Z ∩ G_γ) \ G_γ` as factor, converts that normalization into the orbital integrals
`orbitalIntegral γ νγ` on `G_γ \ G` for a compatible measure `νγ`. The exchange of the central
integral with the orbital integral is I.2.10 (printed p. 23). The statement here is derived
from the quotient integration formula in stages proved in the Library.
