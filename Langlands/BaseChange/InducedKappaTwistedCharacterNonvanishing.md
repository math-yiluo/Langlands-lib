# Nonvanishing of induced `κ`-twisted characters on the regular set

`Langlands.BaseChange.inducedKappaTwistedCharacterNonvanishing` proves
`Langlands.BaseChange.InducedKappaTwistedCharacterNonvanishingStatement.{u, uV}`. Let `F` be a
nonarchimedean local field of characteristic zero, `n > 0`, `B` a block shape of `n`,
`κ : Fˣ →* Circle` continuous, and `π_a` irreducible admissible representations of the blocks
`GL_{n_a}(F)` with `κ`-intertwiners `A_a`. For every Haar measure `μG` on `GL_n(F)`, some
Schwartz–Bruhat function `φ` supported in the regular semisimple set has
`tr(i(π)(φ) ∘ A) ≠ 0`. Here `i(π)` is the normalized product induction of the `π_a`, and `A` is
the induced operator `A(f)(g) = κ(det g) (A₁ ⊗ ⋯ ⊗ A_r)(f(g))`.
[Statement](InducedKappaTwistedCharacterNonvanishingStatement.md)

## Proof

The Lean proof is a composition of results from four modules:

- `inducedKappaTwistedCharacterNonvanishingFromInputs` (module
  `Langlands.BaseChange.InducedKappaTwistedCharacterNonvanishingReduction`) proves
  `KappaTwistedCharacterPositiveRankLocalIntegrabilityStatement.{u, max u uV} →
  InducedKappaTwistedTraceDecompositionStatement.{u, uV} →
  InducedKappaTwistedCharacterNonvanishingStatement.{u, uV}`.
  [Reduction](InducedKappaTwistedCharacterNonvanishingReduction.md)
- `determinantPreimageCharacterLocalIntegrability` (module
  `Langlands.BaseChange.DeterminantPreimageCharacterLocalIntegrabilityProof`) proves
  `DeterminantPreimageCharacterLocalIntegrabilityStatement`. This is Harish-Chandra's local
  integrability of characters for the open subgroups `det⁻¹(N)` of `GL_n(F)`.
  [Determinant preimages](DeterminantPreimageCharacterLocalIntegrabilityProof.md)
- `kappaTwistedCharacterLocalIntegrabilityFromDeterminantPreimage` (module
  `Langlands.BaseChange.KappaTwistedCharacterLocalIntegrabilityReduction`) proves
  `DeterminantPreimageCharacterLocalIntegrabilityStatement.{u, uV} →
  KappaTwistedCharacterLocalIntegrabilityStatement.{u, uV}`, which is local integrability of
  `κ`-twisted characters of `GL_n(F)` in every rank.
  [Twisted characters](KappaTwistedCharacterLocalIntegrabilityReduction.md)
- `inducedKappaTwistedTraceDecomposition` (module
  `Langlands.BaseChange.InducedKappaTwistedTraceDecompositionProof`) proves
  `InducedKappaTwistedTraceDecompositionStatement.{u, uV}`. That statement writes the induced
  twisted trace as a combination of twisted traces of pairwise inequivalent irreducible
  admissible representations, with coefficients not all zero.
  [Decomposition](InducedKappaTwistedTraceDecompositionProof.md)

This module adds `kappaTwistedCharacterPositiveRankLocalIntegrability_of_all`. That lemma
restricts `KappaTwistedCharacterLocalIntegrabilityStatement` to the ranks `n > 0`, which gives
`KappaTwistedCharacterPositiveRankLocalIntegrabilityStatement`. The main theorem then takes the
local integrability inputs at the universes `{u, max u uV}`, because the constituents of the
induced representation have their spaces in `Type (max u uV)`. It takes the decomposition at
`{u, uV}`. Both are passed to `inducedKappaTwistedCharacterNonvanishingFromInputs`.

The reduction proves nonvanishing like this. The decomposition expresses the induced twisted
trace `D` as `∑ᵢ cᵢ tr(ρᵢ(φ) ∘ A'ᵢ)` with `c_{i₀} ≠ 0`. Local integrability represents `D` by the
function `Θ = ∑ᵢ cᵢ Θᵢ`, which is locally constant near every regular semisimple element. A test
function `f₀` with `tr(ρᵢ(f₀) ∘ A'ᵢ) = 1` for `i = i₀` and `0` otherwise gives `D f₀ = c_{i₀} ≠ 0`.
The complement of the regular semisimple set is null, so `Θ` is nonzero at some regular
semisimple element `δ`. The indicator of a small compact open neighbourhood of `δ` is then the
test function.

## Sources

- G. Henniart and B. Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine
  angew. Math. 645 (2010), 41–84: 2.6–2.7 (printed pp. 50–51), `κ`-intertwiners, twisted traces
  and local integrability of twisted characters; 4.10 (printed p. 77), the use of this
  nonvanishing.
- G. Henniart and R. Herb, *Automorphic induction for `GL(n)` (over local non-archimedean
  fields)*, Duke Math. J. 78 (1995), 131–192: 3.9, Theorem and Corollary (printed pp. 142–143),
  the twisted character on the regular set.
