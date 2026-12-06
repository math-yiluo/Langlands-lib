# Central character twists of test functions and character functions

The module `Langlands.BaseChange.CentralCharacterTwist` defines the `χ`-twisted central
average of a function on a group and its orbital average over the quotient by the centre,
proves how both transform under the centre and under conjugation, and records properties of
central characters and character functions of `GL_n(F)` used with these averages.

## Definitions

Let `G` be a group with centre `Z`, `χ : Z → ℂˣ` a character, `μZ` a measure on `Z` and `μQ`
a measure on `G / Z`. Write `out q` for the chosen representative (`Quotient.out`) of a coset
`q ∈ G / Z`.

- `centralTwist χ μZ φ y = ∫_Z χ(z) φ(z y) dμZ(z)`.
- `centralOrbitalAverage χ μZ μQ φ x = ∫_{G/Z} centralTwist χ μZ φ (out q · x · (out q)⁻¹) dμQ(q)`,
  that is `∫_{G/Z} ∫_Z χ(z) φ(z · out q · x · (out q)⁻¹) dμZ(z) dμQ(q)`.

For `G = GL_n(F)` the two definitions are, by definition, the Library's `centralAverage` and
`centralOrbitalIntegral` (module `Langlands.BaseChange.CentralCharacterOrbitalIntegral`); see
`centralTwist_eq_centralAverage` and `centralOrbitalAverage_eq_centralOrbitalIntegral` below.
They are stated here for an arbitrary group because the transformation rules below hold in
that generality. For `G = GL_n(F)`, the second expression at `x = γ` is the left side of the
identity in `Langlands.BaseChange.EllipticSupportedOrbitalCharacterExpansionStatement`. The
module `Langlands.BaseChange.EllipticCentralOrbitalConversion` compares it with the
`χ`-weighted central average of orbital integrals in
`Langlands.BaseChange.EllipticOrbitalPseudoCoefficientExistenceStatement`.

## Statements

- `centralTwist_eq_centralAverage`, `centralOrbitalAverage_eq_centralOrbitalIntegral`: for
  `G = GL_n(F)`, `centralTwist χ μZ h = centralAverage χ μZ h` and
  `centralOrbitalAverage χ μZ μQ h = centralOrbitalIntegral χ μZ μQ h`; both hold by
  definition (`rfl`).
- `conj_mul_center`: for `w ∈ Z`, `(a w) x (a w)⁻¹ = a x a⁻¹`.
- `conj_center_mul`: for `w ∈ Z`, `a (w x) a⁻¹ = w (a x a⁻¹)`.
- `centralTwist_center_mul`, `centralTwist_mul_center`: if `μZ` is right-invariant and
  multiplication on `Z` is measurable, then for `w ∈ Z`
  `centralTwist χ μZ φ (w y) = χ(w)⁻¹ · centralTwist χ μZ φ y`, and likewise for `y w`.
- `centralOrbitalAverage_center_mul`, `centralOrbitalAverage_mul_center`: under the same
  hypotheses, `centralOrbitalAverage χ μZ μQ φ (w x) = χ(w)⁻¹ · centralOrbitalAverage χ μZ μQ φ x`,
  and likewise for `x w`.
- `centralOrbitalAverage_conj`: if `μQ` is right-invariant and multiplication on `G / Z` is
  measurable, then `centralOrbitalAverage χ μZ μQ φ (g x g⁻¹) = centralOrbitalAverage χ μZ μQ φ x`
  for all `g, x ∈ G`. No hypothesis on `μZ` is needed.
- `continuous_centralCharacter_of_isOpen_ker`: for a topological group `G`, a character `χ` of
  the centre whose kernel is open is continuous as a function `Z → ℂ`.

For `GL_n(F)`, `F` a non-archimedean local field:

- `centralCharacter_unitary_of_isSquareIntegrable`: if `π` is irreducible and
  square-integrable (`IsSquareIntegrable`) and `χ` is a central character of `π`
  (`HasCentralCharacterRep π χ`), then `‖χ(z)‖ = 1` for all `z` and the kernel of `χ` is open.
- `exists_measurable_characterFunction` (`F` of characteristic zero, Borel σ-algebra on
  `GL_n(F)`): every irreducible admissible `ρ` has a character function `Θ`
  (`IsCharacterFunction ρ hρ Θ`) that is constant on a neighbourhood of every regular
  semisimple element and is Borel measurable.
- `characterFunction_conj_of_isRegularSemisimple` (`F` of characteristic zero): let `ρ` be an
  admissible representation (`IsAdmissible ρ`; irreducibility is not assumed) and `Θ` a
  character function of `ρ` (`IsCharacterFunction ρ hρ Θ`) that is constant near every regular
  semisimple element. Then `Θ(a y a⁻¹) = Θ(y)` whenever `y` and `a y a⁻¹` are regular
  semisimple.
- `characterFunction_center_mul_of_isRegularElliptic` (`F` of characteristic zero): let `ρ` and
  `Θ` be as in the previous item, and assume in addition that `χ` is a central character of
  `ρ` (`HasCentralCharacterRep ρ χ`). Then `Θ(z y) = χ(z) Θ(y)` for all `z ∈ Z` and every
  regular elliptic `y`.

## Proofs

The two conjugation identities are group computations using that `w` commutes with every
element.

For `centralTwist_center_mul`, right invariance of `μZ` (`integral_mul_right_eq_self`)
rewrites `∫_Z χ(z) φ(z w y) dμZ` as `∫_Z χ(z w⁻¹) φ(z y) dμZ`, and
`χ(z w⁻¹) = χ(w)⁻¹ χ(z)`. The right-multiplication version follows because `y w = w y`.
The orbital-average versions follow pointwise in `q`: by `conj_center_mul`,
`out q · (w x) · (out q)⁻¹ = w · (out q · x · (out q)⁻¹)`.

For `centralOrbitalAverage_conj`, let `H(q)` be the integrand at `x`. The representative of
`q · [g]` is `out q · g · w` for some `w ∈ Z` (`QuotientGroup.mk_out_eq_mul`), so by
`conj_mul_center` the integrand at `g x g⁻¹` equals `H(q · [g])`; right invariance of `μQ`
(`integral_mul_right_eq_self`) concludes.

For `continuous_centralCharacter_of_isOpen_ker`: near `z₀` the set `z₀ · ker χ` is open and
`χ` is constant equal to `χ(z₀)` on it, so `χ` is continuous at `z₀`.

For `centralCharacter_unitary_of_isSquareIntegrable`: square integrability with respect to a
Haar measure on `G / Z` (which exists, `exists_isHaarMeasure_centralQuotient`) provides a
unitary central character with open kernel (`UnitaryCentralCharacter`, fields `norm_eq_one`
and `isOpen_ker`). Since `π` is irreducible its space is nonzero, and evaluating both central
characters on a nonzero vector shows they agree with `χ`.

For `exists_measurable_characterFunction`: `characterLocalIntegrability` gives a character
function `Θ₀` that is constant near every regular semisimple element, and
`regularSemisimpleOpenConull` shows that the regular semisimple set `S` is open with null
complement for every Haar measure. The function equal to `Θ₀` on `S` and to `0` off `S` agrees
with `Θ₀` almost everywhere, hence is again a character function
(`IsCharacterFunction.congr_ae`); it is still constant near every point of `S` because `S` is
open; and it is measurable because `Θ₀` is continuous on the open set `S`
(`ContinuousOn.measurable_piecewise`).

For the last two statements: a character function constant near `y` has a local character
value `Θ(y)` at `y` (`IsCharacterFunction.hasCharacterValue`). Local character values are
unique (`HasCharacterValue.unique`), are invariant under conjugation
(`HasCharacterValue.conjugate`), and are multiplied by `χ(z)` under left multiplication by a
central `z` (`hasCharacterValue_mul_left_of_scalar`). Regular ellipticity is preserved by
multiplication by central elements (`isRegularElliptic_center_mul`).

## Sources

Henniart–Lemaire, *Changement de base et induction automorphe pour `GL_n` en caractéristique
non nulle*, Mém. SMF 124 (2011), DOI 10.24033/msmf.436, source ID
`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, at `E = F`:
I.2.10 (printed pp. 22–23) defines the `ω`-twisted average `f_ω(γ) = ∫_Z ω(z) f(z γ) dz` over
the centre and exchanges it with orbital integrals, `Λ(f_ω, γ) = ∫_Z ω(z) Λ(f, z γ) dz`.
II.2.6 (printed p. 66) uses the central average to obtain functions transforming under the
centre by a character and forms their ordinary orbital integrals on `G_γ(F) \ G(F)`. II.2.7
(printed p. 67) computes their traces on the quotient of `G(F)` by the centre, at `E = F`. The
normalization of orbital integrals at regular elliptic elements on the quotient by the centre
is II.4.10 (printed p. 93).
The transformation rules proved here are the elementary invariance properties of these
averages under central translation and conjugation, derived from invariance of Haar measure.
The local constancy of characters on the regular semisimple set is Harish-Chandra's local
integrability theorem, in the form `characterLocalIntegrability` of the Library.
