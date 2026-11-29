# Discrete-series σ-lifts from globalization and the elliptic criterion

The module `Langlands.BaseChange.DiscreteSeriesSigmaLiftReduction` (namespace
`Langlands.BaseChange`) states the proposition `DiscreteSeriesSigmaLiftReductionStatement` and
proves it as `discreteSeriesSigmaLift_of_globalization_and_elliptic_criterion`. The proposition
derives `DiscreteSeriesSigmaLiftStatement` (existence of σ-lifts of essentially
square-integrable representations of `GL_n`, σ-discrete for square-integrable ones) from four
propositions of the Library. The module proves none of the four.

## Statement

`DiscreteSeriesSigmaLiftReductionStatement.{uF, uE, uLower, uUpper}` is the implication

`GeneralLinearDiscreteSeriesGlobalizationStatement.{0, uLower, 0}` →
`CuspidalCyclicBaseChangeLiftAnyDegreeStatement.{0, 0, 0}` →
`EllipticDiscreteTraceSeparationStatement.{uF, uF, uLower, uLower}` →
`GenericSigmaEllipticDiscreteStatement.{uF, uE, uUpper}` →
`DiscreteSeriesSigmaLiftStatement.{uF, uE, uLower, uUpper}`.

Here `uF` and `uE` are the universes of the local fields `F` and `E`, and `uLower` and
`uUpper` those of the carriers of the representations of `GL_n(F)` and `GL_n(E)`. The four
hypotheses are:

- `GeneralLinearDiscreteSeriesGlobalizationStatement` (module
  `Langlands.TraceFormula.GeneralLinearDiscreteSeriesGlobalizationStatement`; a variant of
  Arthur–Clozel, Chapter 1, Lemma 6.5): an irreducible admissible square-integrable representation of
  `GL_{r+1}` at a finite place `v₀` of a number field, `0 < r`, is up to a unitary unramified
  determinant twist the component at `v₀` of a cuspidal realization with unitary central
  character, whose spectral presentation has irreducible admissible finite components that are
  supercuspidal at two further prescribed places. It is used for number fields in `Type`.
- `CuspidalCyclicBaseChangeLiftAnyDegreeStatement` (module
  `Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeStatement`; Arthur–Clozel,
  Chapter 1, §6.3): global cyclic base change of a cuspidal representation that is
  supercuspidal at two split places, with a σ-lift identity at every finite place with a single
  place above it. It is used for number fields in `Type`.
- `EllipticDiscreteTraceSeparationStatement` (module
  `Langlands.BaseChange.EllipticDiscreteTraceSeparationStatement`): an irreducible essentially
  square-integrable representation whose character is a linear combination of the characters
  of a finite family of such representations on regular elliptic tests is equivalent to a member
  of the family. It is used over `F` with representations on the carrier of `π`.
- `GenericSigmaEllipticDiscreteStatement` (module
  `Langlands.BaseChange.GenericSigmaEllipticDiscreteStatement`; Arthur–Clozel, Chapter 1,
  Lemma 2.11; Henniart–Lemaire II.5.8 and II.5.15): a generic representation of `GL_{r+1}(E)`
  with unitary central character and nonzero twisted trace at a test whose σ-orbital integrals
  vanish off the σ-elliptic set is a σ-discrete series.

## Proof

**Ranks zero and one.** `discreteSeriesSigmaLift_of_rank_le_one` (module
`Langlands.BaseChange.DiscreteSeriesSigmaLiftSmallRank`) gives a σ-lift with constant `1`,
the norm pullback of the determinant character, which is σ-discrete when the lower
representation is square-integrable. No hypothesis is used.

**Rank at least two, square-integrable `π`** (`discreteSeriesSigmaLift_of_squareIntegrable`,
private). Write the rank as `r + 1` with `0 < r`.

1. `cyclicGlobalizationWithSplitPlaces` realizes `E/F` with `σ` as the completions `L_w/K_p` of
   a cyclic extension of number fields `L/K` at a place `p` with a single place `w` above it,
   with continuous field isomorphisms `a : F ≃ K_p`, `b : E ≃ L_w` compatible with `σ`, two
   distinct split auxiliary places `v₁, v₂`, and all infinite places split.
2. The transport `R` of `π` to `GL_{r+1}(K_p)` along `a` is irreducible, admissible and
   square-integrable. The globalization hypothesis gives a cuspidal realization `S` with a
   spectral presentation `D` supercuspidal at `v₁` and `v₂`, and a unitary unramified character
   `χ` of `K_pˣ` with `R ⊗ (χ ∘ det)` equivalent to the component of `D` at `p`.
3. The cyclic lifting hypothesis applied to `D`, `v₁`, `v₂` gives a cuspidal realization `T` over
   `L` with presentation `P` and the σ-lift identity at `p` over `K_p ⊗_K L`.
   `distinguishedTensorLiftTransport` moves it to the completion `L_w` and
   `sigmaLiftFieldEquivTransport` moves it along `a` and `b` to a σ-lift over `E/F` of
   `π ⊗ (ω ∘ det)`, where `ω = χ ∘ a`; continuity of `χ` follows from its triviality on the
   units of valuation one.
4. `sigmaLiftFieldTwist` with `ω⁻¹` (determinant norm twisting) cancels the twist: the twist
   `ρ₀` of the transported upper component by `ω⁻¹ ∘ N_{E/F} ∘ det` is a σ-lift of `π`.
   `universeLiftRepresentation` places it on a carrier in `Type uUpper`.
5. The upper component is generic (`CuspidalSpectralPresentation.exists_generic_at_completion`),
   genericity is transported along `b` and through the determinant twist
   (`determinantTwistFunctionalEquiv`), and the finite component of the unitary central
   character of `T`, multiplied by the unitary character `ω⁻¹ ∘ N ∘ det` on the centre, is a
   unitary central character of `ρ₀`.

**σ-discreteness** (`isSigmaDiscreteSeries_of_elliptic_trace_separation`, private). Let `H` be
the norm subgroup `N_{E/F}(Eˣ)`, open of finite index in `Fˣ`. If the character of `π` vanished
on every test supported on regular elliptic elements with determinant in `H`, then
`ellipticTwistRigidity_of_separation`, applied with both representations equal to `π` and
proportionality scalar `t = 0`, would give `t ≠ 0` from the separation hypothesis, which is
absurd. So such a test `f` has `tr π(f) ≠ 0`. By `ellipticNormCriterion` every point of its
support is a norm, so `f` vanishes off the norms (`vanishesOffNorms_of_isNorm_support`), and
`ellipticTransfer` gives a test `φ` concordant with `f` and supported on σ-elliptic elements.
The σ-elliptic set is stable under σ-conjugation (`isSigmaElliptic_twistedConj_iff`), so the
σ-orbital integrals of `φ` vanish at every element that is not σ-elliptic. The σ-lift identity
gives `tr(ρ(φ) ∘ A) = c · tr π(f) ≠ 0` with `c ≠ 0`, and the generic σ-elliptic criterion,
with the genericity and unitary central character of step 5, makes `ρ` a σ-discrete series.

**Essentially square-integrable `π` that is not square-integrable.** Here `π ⊗ |det|^{-s}` is
square-integrable for some real `s`. Apply the previous case to it, then `sigmaLiftFieldTwist`
with the inverse character `|·|^{s}` and transport along the equivalence that cancels the two
twists. The σ-discreteness clause of the target is vacuous in this case.

## Sources

The construction is the global method of Arthur–Clozel, *Simple Algebras, Base Change, and the
Advanced Theory of the Trace Formula* (1989), Chapter 1, §6.3 (printed pp. 54–56) with
Lemma 6.5, and Lemma 2.11 (printed pp. 18–19) for σ-discreteness. Henniart–Lemaire,
*Changement de base et induction automorphe pour GL_n en caractéristique non nulle* (2011),
II.4.6–II.4.7 (printed pp. 88–89) give the statement in this form and the passage to
essentially square-integrable representations by twisting; II.6.1 (printed p. 118) refers to
Arthur–Clozel §6.3 in characteristic zero.

The globalization hypothesis is a variant of Arthur–Clozel's Lemma 6.5. There the global
representation is constructed with Kazhdan's pseudo-coefficients and has a Steinberg component
at an inert place, which rules out global self-twists and enters the normalization of the
constant after (6.3). The Library statement instead prescribes two supercuspidal auxiliary
places and allows a unitary unramified determinant twist at `v₀`. The globalization and cuspidal
lifting hypotheses supply the global representation and its local σ-lift identity. Finite
elliptic trace separation then supplies the nonzero test on the elliptic norm locus used to
prove σ-discreteness.
