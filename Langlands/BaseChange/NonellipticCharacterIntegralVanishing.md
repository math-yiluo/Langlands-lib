# Integrals against class functions vanishing on the regular elliptic set

The module `Langlands.BaseChange.NonellipticCharacterIntegralVanishing` proves two facts about
`G = GL_n(F)`, for a nonarchimedean local field `F` of characteristic zero, a Haar measure `μ`
on `G` (Borel σ-algebra), and a Schwartz–Bruhat function `f` on `G` whose orbital integrals
vanish off the regular elliptic set (`OrbitalIntegralsVanishOffElliptic μ f`: the orbital
integral of `f` is `0` at every regular semisimple element that is not regular elliptic, for
every choice of measures).

## Statements

- `integral_mul_eq_zero_of_eq_zero_on_regularElliptic`: let `Θs : G → ℂ` be locally integrable
  for `μ`, invariant under conjugation at the regular semisimple elements
  (`Θs (x⁻¹ t x) = Θs t` whenever `t` and `x⁻¹ t x` are regular semisimple) and `0` at every
  regular elliptic element. Then `∫ f Θs dμ = 0`.
- `distribution_eq_integral_regularElliptic_indicator`: let `ρ` be an admissible
  representation of `G` and `Θ` a character function of `ρ` (`IsCharacterFunction ρ hρ Θ`,
  module `Langlands.BaseChange.CharacterFunction`) that is constant near every regular
  semisimple element. Then
  `Character.distribution μ ρ hρ f = ∫ f · 1_E Θ dμ`, where `E` is the set of regular elliptic
  elements and `1_E Θ` is `Θ` on `E` and `0` off `E` (`Set.indicator`).

## Proofs

`integral_mul_eq_zero_of_eq_zero_on_regularElliptic` is the Weyl-decomposition part (steps 4
and 5) of the proof of `ellipticTraceDeterminationFromLocalIntegrability` (module
`Langlands.BaseChange.EllipticTraceDeterminationReduction`), stated for a single function `Θs`
with the hypotheses that proof derives there for a combination of characters.

1. `g = f Θs` is integrable: a locally integrable function times a continuous compactly
   supported one. Its integral equals its integral over the regular semisimple set, whose
   complement is null (`regularSemisimpleOpenConull`).
2. With a set `S` of representatives of the conjugacy classes of maximal tori
   (`WeylTorus.exists_isRepresentativeSet`), Haar measures on the tori with compatible measures
   `ν_T` on `T(F) \ G` (`WeylTorus.exists_ordinaryMeasures`), the local Haar pushforward
   identities (`ordinaryWeylHaarLocalPushforwards`) and the absolute value of the Weyl
   discriminant as weight, the ordinary Weyl decomposition
   (`ordinaryWeylIntegralDecomposition`) writes `∫ g dμ` as a sum over `T ∈ S` of integrals
   over the regular points `t` of `T(F)` of weighted inner integrals `∫ g(x⁻¹ t x) dν_T(x)`.
3. For a regular point `t`, each `x⁻¹ t x` is regular semisimple
   (`isRegularSemisimple_ordinaryOrbitMap`), so `g(x⁻¹ t x) = Θs t · f(x⁻¹ t x)` and the inner
   integral is `Θs t · ∫ f(x⁻¹ t x) dν_T(x)`. If `t` is regular elliptic, `Θs t = 0`.
   Otherwise `WeylTorus.exists_orbitalIntegral_eq` identifies the integral with an orbital
   integral of `f` at `t`, which is `0` by hypothesis. So every term vanishes.

`distribution_eq_integral_regularElliptic_indicator`: since `Θ` is a character function,
`tr ρ(f) = ∫ f Θ dμ`, and `Θ = 1_E Θ + 1_{Eᶜ} Θ`; both products with `f` are integrable
(`E` is open, `isOpen_regularElliptic`). The function `1_{Eᶜ} Θ` is locally integrable and
`0` on `E`. It is invariant under conjugation at the regular semisimple elements: character
values at regular semisimple points are invariant under conjugation
(`HasCharacterValue.conjugate`, `HasCharacterValue.unique`, via
`IsCharacterFunction.hasCharacterValue` and the local constancy of `Θ`), and `E` is stable
under conjugation (`isRegularElliptic_mul_conj_inv_iff`, module
`Langlands.BaseChange.EllipticCharacterOrthogonalityReduction`). The first theorem then gives
`∫ f · 1_{Eᶜ} Θ dμ = 0`.

## Sources

- Henniart–Lemaire, *Changement de base et induction automorphe pour `GL_n` en caractéristique
  non nulle*, Mém. SMF 124 (2011), source ID
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, II.2.10,
  formula (2), printed p. 72: for a locally integrable `θ` on `G(F)` invariant under conjugation
  at almost every regular element,
  `∫ f θ = ∑_T |W_T(F)|⁻¹ ∫_{T(F)} |D_G(γ)|_F Λ(f, γ) θ(γ) dγ`. The first theorem is the case of
  this formula in which `θ` vanishes on the elliptic tori and the orbital integrals `Λ(f, γ)` of
  `f` vanish on the other tori.
- Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*
  (1989), source ID `arthur-clozel-1989-base-change`, Chapter 1, proof of Lemma 2.12, printed
  p. 19: for a pseudo-coefficient `φ` whose twisted orbital integrals vanish off the σ-elliptic
  set, the identity `1 = trace(Π(φ) I_σ) = ∫ Θ_{Π,σ}(g) φ(g) dg` is used to relate traces to the
  values of the twisted character on the σ-elliptic set. The second theorem is the ordinary
  (untwisted) form of this step: the trace is the integral over the regular elliptic set.
