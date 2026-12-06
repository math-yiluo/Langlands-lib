# Central orbital averages of a pseudo-coefficient on the regular elliptic set

The module `Langlands.BaseChange.EllipticPseudoCoefficientCentralAverage` proves, from four
statements of the Library used as hypotheses, that the central orbital average of a
pseudo-coefficient `f` of a discrete series representation `π` of `G = GL_n(F)` equals the
complex conjugate of the character of `π` at every regular elliptic element, provided the
orbital integrals of `f` vanish at the regular semisimple non-elliptic elements. Here `F` is a
non-archimedean local field of characteristic zero, `0 < n`, `Z` is the centre of `G`, `E` the
set of regular elliptic elements of `G`, `out q` the chosen representative of a coset
`q ∈ G / Z`, and

`Λ_φ(y) = centralOrbitalAverage χ μZ μ̄ φ y = ∫_{G/Z} ∫_Z χ(z) φ(z · out q · y · (out q)⁻¹) dμZ dμ̄`

(module `Langlands.BaseChange.CentralCharacterTwist`), where `μ̄` is the image on `G / Z`, under
the inversion homeomorphism `Induction.quotientInversion`, of a measure `νZ` on `Z \ G`
compatible (`IsCompatible`) with a Haar measure `μ` on `G` and a Haar measure `μZ` on `Z`.

## Statements

Only the main theorem assumes `0 < n`. Among the lemmas, `isRegularElliptic_center_mul_iff`,
`isRegularElliptic_out_of_mem` and `integral_mul_indicator_eq_integral_weyl` use that `F` has
characteristic zero; the others hold for any non-archimedean local field `F`.

Auxiliary lemmas.

- `isRegularElliptic_center_mul_iff`: `z y` is regular elliptic if and only if `y` is, for `z`
  central.
- `isRegularElliptic_out_of_mem`: if `x ∈ G / Z` is the image of a regular elliptic element,
  then `out x` is regular elliptic.
- `star_inv_of_norm_eq_one`: `conj(u⁻¹) = u` for a complex number `u` of norm one.

Unfolding over the centre followed by the elliptic Weyl formula. In the three lemmas below `G`
and `G / Z` carry Borel σ-algebras, `μZ` is also right invariant, `μ̄` is inversion invariant,
and `ν` is a measure on `G / Z` satisfying `EllipticWeylIntegrationFor μ̄ ν` (module
`Langlands.BaseChange.EllipticCharacterOrthogonalityReduction`). That is, for every
`Φ : G / Z → ℂ` integrable on the image of `E` for `μ̄`: for `ν`-almost every `x` the function
`g ↦ Φ(g x g⁻¹)` is `μ̄`-integrable, the function `x ↦ ∫ Φ(g x g⁻¹) dμ̄(g)` is `ν`-integrable,
and `∫_{E/Z} Φ dμ̄ = ∫ (∫ Φ(g x g⁻¹) dμ̄(g)) dν(x)`. The proofs below use both the identity and
the integrability of the outer integrand.

- `integral_eq_integral_weyl_of_center_average`: let `Ψ : G → ℂ` be strongly measurable,
  `μ`-integrable and zero off `E`, and let `Φ : G → ℂ` satisfy `Φ(y z) = Φ(y)` for `z ∈ Z` and
  `∫_Z Ψ(z y) dμZ(z) = Φ(y)` for all `y`. Then
  `x ↦ ∫_{G/Z} Φ(out g · out x · (out g)⁻¹) dμ̄(g)` is `ν`-integrable and its `ν`-integral is
  `∫_G Ψ dμ`.
- `integral_mul_indicator_eq_integral_weyl`: assume moreover that `ν` is carried by the image
  of `E` in `G / Z`, let `χ : Z →* ℂˣ` be a character, let `Θ : G → ℂ` be measurable and locally
  `μ`-integrable with `Θ(z y) = χ(z) Θ(y)` and `Θ(a y a⁻¹) = Θ(y)` for `z ∈ Z`, `a ∈ G` and
  regular elliptic `y`, and let `φ : G → ℂ` be continuous with compact support. Then
  `x ↦ Θ(out x) Λ_φ(out x)` is `ν`-integrable and
  `∫_G φ · 1_E Θ dμ = ∫ Θ(out x) Λ_φ(out x) dν(x)`.
- `integral_mul_star_eq_integral_weyl`: let `χ` take values of norm one, let `Λ : G → ℂ` satisfy
  `Λ(z y) = χ(z)⁻¹ Λ(y)` and `Λ(a y a⁻¹) = Λ(y)` for all `z ∈ Z` and `a, y ∈ G`, and let
  `h : G → ℂ` vanish off `E`, with `h · conj Λ` strongly measurable and `μ`-integrable. Then
  `x ↦ Λ_h(out x) conj Λ(out x)` is `ν`-integrable and
  `∫_G h · conj Λ dμ = ∫ Λ_h(out x) conj Λ(out x) dν(x)`.

Main theorem.

- `centralOrbitalAverage_eq_star_of_isPseudoCoefficient`: assume
  `EllipticOrbitalCoefficientStatement`, `EllipticCoefficientTraceStatement`,
  `EllipticHeckeOrbitalLocalConstancyStatement` and
  `EllipticSupportedOrbitalCharacterExpansionStatement`. Let `F` be a non-archimedean local
  field of characteristic zero and `0 < n`; give `G` its Borel σ-algebra and `G / Z` the
  σ-algebra `centralQuotientMeasurableSpace F n`. Let `μ` be a Haar measure on `G`, `μZ` a
  left and right invariant Haar measure on `Z`, and `νZ` a measure on `Z \ G` compatible with
  `μ` and `μZ`, with image `μ̄` on `G / Z`. Let `π` be an irreducible admissible
  square-integrable representation of `G` on a complex vector space, with central character
  `χ` (`HasCentralCharacterRep π χ`), and let `f` be a Schwartz–Bruhat function that is a
  pseudo-coefficient of `π` relative to `μ` (`IsPseudoCoefficient μ χ π hπ f`) and whose
  orbital integrals vanish at the regular semisimple non-elliptic elements
  (`OrbitalIntegralsVanishOffElliptic μ f`). Then for every regular elliptic `γ` and every
  `θ` with `HasCharacterValue π hπ γ θ`,

  `centralOrbitalAverage χ μZ μ̄ f γ = conj θ`.

## Proofs

`isRegularElliptic_center_mul_iff` applies `isRegularElliptic_center_mul` to `z` and to `z⁻¹`.
`isRegularElliptic_out_of_mem` writes `out (mk g) = z g` with `z` central
(`exists_center_out_mk`). `star_inv_of_norm_eq_one` uses `u · conj u = |u|² = 1`.

`integral_eq_integral_weyl_of_center_average`. The unfolding formula
`integral_eq_integral_centralQuotient_out` (module
`Langlands.BaseChange.CentralQuotientUnfolding`) gives the `μ̄`-integrability of
`q ↦ ∫_Z Ψ(z · out q) dμZ = Φ(out q)` and `∫_G Ψ dμ = ∫_{G/Z} Φ(out q) dμ̄(q)`. The Weyl
identity applied to `q ↦ Φ(out q)` gives the `ν`-integrability and the identity with the
integral over the image of `E`; `conj_out_eq_of_center_invariant` (same module) rewrites
`Φ(out(g x g⁻¹))` as `Φ(out g · out x · (out g)⁻¹)`, by the right `Z`-invariance of `Φ`.
Finally `Φ(out q) = ∫_Z Ψ(z · out q) dμZ = 0` when `q` is not the image of a regular elliptic
element, since then no `z · out q` is regular elliptic; so the integral over the image of `E`
is the integral over `G / Z`.

`integral_mul_indicator_eq_integral_weyl`. Apply the previous lemma to `Ψ = φ · 1_E Θ` and
`Φ = 1_E Θ · centralTwist χ μZ φ`, where `centralTwist χ μZ φ (y) = ∫_Z χ(z) φ(z y) dμZ(z)`.
`Ψ` is integrable as the product of a locally integrable function by a continuous function
with compact support. The identity `∫_Z Ψ(z y) dμZ = Φ(y)` follows from `Θ(z y) = χ(z) Θ(y)` on
`E` and the `Z`-stability of `E`; the right `Z`-invariance of `Φ` from the same relation and
`centralTwist_center_mul`, the factors `χ(w)` and `χ(w)⁻¹` cancelling. For `ν`-almost every `x`
the element `out x` is regular elliptic, and then so is each conjugate
`out g · out x · (out g)⁻¹`, at which `Θ` takes the value `Θ(out x)`; hence the `ν`-integrand
is almost everywhere `Θ(out x) Λ_φ(out x)`.

`integral_mul_star_eq_integral_weyl`. Apply the first lemma to `Ψ = h · conj Λ` and
`Φ = centralTwist χ μZ h · conj Λ`. Since `|χ(z)| = 1`, `conj Λ(z y) = χ(z) conj Λ(y)`, which
gives both `∫_Z Ψ(z y) dμZ = Φ(y)` and the right `Z`-invariance of `Φ`. By conjugation
invariance of `Λ`, the `ν`-integrand is `Λ_h(out x) conj Λ(out x)` at every `x`.

`centralOrbitalAverage_eq_star_of_isPseudoCoefficient`. The measure `μ̄` is a Haar measure
(`IsCompatible.isHaarMeasure_map_quotientInversion`), inversion invariant
(`centralQuotient_isInvInvariant`), hence right invariant. The character `χ` takes values of
norm one and has open kernel (`centralCharacter_unitary_of_isSquareIntegrable`), so it is
continuous. Let `ν` be the measure given by `ellipticWeylIntegration`, carried by the image of
`E` and satisfying the Weyl identity for `μ̄`. Let `Θπ` be a measurable character function of
`π`, locally constant at regular semisimple elements (`exists_measurable_characterFunction`);
then `θ = Θπ(γ)` by uniqueness of character values. Write `Λf = Λ_f`.

1. By `eventually_centralOrbitalAverage_eq` (module
   `Langlands.BaseChange.EllipticCentralOrbitalFubini`, which uses
   `EllipticHeckeOrbitalLocalConstancyStatement`), `Λf` is constant near `γ`; so is `Θπ`, and
   `E` is open. Choose a compact open `W ∋ γ` inside `E` on which `Θπ` and `Λf` are constant
   (`exists_isCompact_isClopen_subset`), and let `h` be its characteristic function as a
   Schwartz–Bruhat function (`Hecke.TestFunction.characteristic`). Then `∫_G h dμ = μ(W) ≠ 0`.
2. `EllipticSupportedOrbitalCharacterExpansionStatement` applied to `h` gives irreducible
   square-integrable representations `ρ_1, …, ρ_k` with central character `χ` and constants
   `a_i` with `Λ_h(γ') = Σ a_i conj Θ_i(γ')` at every regular elliptic `γ'`, where `Θ_i` is a
   measurable character function of `ρ_i` chosen as for `π`.
3. `ellipticCharacterProduct_orthogonality_of_weyl` (module
   `Langlands.BaseChange.EllipticCharacterOrthogonalityReduction`, which uses
   `EllipticOrbitalCoefficientStatement` and `EllipticCoefficientTraceStatement`) gives the
   `ν`-integrability of `x ↦ Θπ(out x) conj Θ_i(out x)` (the function `ellipticCharacterProduct`
   at points of the image of `E`) with integral `1` if `π ≅ ρ_i` and `0` otherwise.
4. Spectral side: `integral_mul_indicator_eq_integral_weyl` with `φ = h` and `Θ = Θπ`, step 2
   and step 3 give `Θπ(γ) ∫ h dμ = ∫ h · 1_E Θπ dμ = Σ a_i [π ≅ ρ_i]`.
5. For each `i`, `integral_mul_indicator_eq_integral_weyl` with `φ = f` and `Θ = Θ_i` gives the
   `ν`-integrability of `x ↦ Θ_i(out x) Λf(out x)` and identifies its integral with
   `∫ f · 1_E Θ_i dμ`. By `distribution_eq_integral_regularElliptic_indicator` (module
   `Langlands.BaseChange.NonellipticCharacterIntegralVanishing`), since the orbital integrals of
   `f` vanish off `E`, this is the trace `tr ρ_i(f)`, which is `1` if `ρ_i ≅ π` and `0`
   otherwise because `f` is a pseudo-coefficient of `π` (`Character.distribution_eq_of_equiv`
   and `isTemperedRep_of_isSquareIntegrable`).
6. Orbital side: `Λf(z y) = χ(z)⁻¹ Λf(y)` and `Λf` is conjugation invariant
   (`centralOrbitalAverage_center_mul`, `centralOrbitalAverage_conj`), so
   `integral_mul_star_eq_integral_weyl` with `Λ = Λf` applies; with step 2, the conjugate of
   step 5 and `∫ conj = conj ∫` it gives
   `conj Λf(γ) ∫ h dμ = ∫ h · conj Λf dμ = Σ a_i [ρ_i ≅ π]`.
7. The sums in steps 4 and 6 are equal, as isomorphism is symmetric; dividing by
   `∫ h dμ ≠ 0` gives `Θπ(γ) = conj Λf(γ)`, that is, `Λf(γ) = conj θ`.

## Sources

Henniart–Lemaire, *Changement de base et induction automorphe pour `GL_n` en caractéristique
non nulle*, Mém. SMF 124 (2011), DOI 10.24033/msmf.436, source ID
`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, at `E = F`,
`σ = 1`: II.4.9 (orthogonality of discrete series characters on the elliptic set, printed
p. 92), II.4.10, Lemme 1 (the simple local trace formula for elliptic functions, printed
p. 93; as printed, the formula already identifies the coefficients of the expansion of the
elliptic orbital integrals as traces), and II.5.13–14 (pseudo-coefficients and their
ellipticity, printed pp. 113–117). Kazhdan, *Cuspidal geometry of p-adic groups*, J. Analyse
Math. 47 (1986), Theorem K (printed p. 7), source ID `kazhdan-1986-cuspidal-geometry`, is the
compact-centre analogue (§1.1 there assumes the centre compact). Its part (b) prints
`∫_G h(g⁻¹ x g) dg = Θ_π(x)`, without complex conjugation; the conjugation `conj θ` here
follows Henniart–Lemaire II.4.10, Lemme 1.

The Lean proof does not invoke II.4.10, Lemme 1, for the pseudo-coefficient itself. Steps 1–7
above derive the value of `Λf(γ)` from elliptic character orthogonality
(`EllipticCoefficientTraceStatement` together with `EllipticOrbitalCoefficientStatement`) and
the expansion input `EllipticSupportedOrbitalCharacterExpansionStatement`. They compare the two
expansions of `∫ h · conj Λf dμ` and `∫ h · Θπ dμ` for the characteristic function `h` of a
small compact open neighbourhood of `γ`. That neighbourhood lies in the regular elliptic set,
and both `Θπ` and `Λf` are constant on it, the latter by
`EllipticHeckeOrbitalLocalConstancyStatement`.
