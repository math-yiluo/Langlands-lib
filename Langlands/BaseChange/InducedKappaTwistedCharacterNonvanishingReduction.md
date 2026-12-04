# Nonvanishing of induced `κ`-twisted characters on the regular set from two inputs

The module `Langlands.BaseChange.InducedKappaTwistedCharacterNonvanishingReduction` states and
proves that `InducedKappaTwistedCharacterNonvanishingStatement` follows from the local
integrability of `κ`-twisted characters of irreducible representations and from the
decomposition of the induced `κ`-twisted trace into irreducible `κ`-twisted traces.

## Statement

`InducedKappaTwistedCharacterNonvanishingFromInputsStatement.{u, uV}` is the implication

```text
KappaTwistedCharacterPositiveRankLocalIntegrabilityStatement.{u, max u uV} →
  InducedKappaTwistedTraceDecompositionStatement.{u, uV} →
    InducedKappaTwistedCharacterNonvanishingStatement.{u, uV}
```

The three propositions are:

- `KappaTwistedCharacterPositiveRankLocalIntegrabilityStatement` (module
  `Langlands.BaseChange.KappaTwistedCharacterPositiveRankLocalIntegrabilityStatement`): for a nonarchimedean
  local field `F` of characteristic zero, `n ≥ 1` and an irreducible admissible representation
  `ρ` of `GL_n(F)` with a `κ`-intertwiner `A'`, the twisted character `φ ↦ tr(ρ(φ) ∘ A')` is
  represented by a function, locally integrable for every Haar measure, that is locally
  constant near every regular semisimple element (Henniart–Lemaire 2010, 2.7). It is used at
  the universe `max u uV` of the representation spaces, the universe of the constituents of the
  induced representation, and at the positive rank `n` of the target.
- `InducedKappaTwistedTraceDecompositionStatement` (module
  `Langlands.BaseChange.InducedKappaTwistedTraceDecompositionStatement`): the twisted trace
  `tr(i(π)(φ) ∘ A)` of the normalized product induction `i(π) = i(π₁, …, π_r)` with its induced
  operator `A` equals `∑ᵢ cᵢ tr(ρᵢ(φ) ∘ A'ᵢ)` for finitely many pairwise inequivalent irreducible
  admissible `ρᵢ` with `κ`-intertwiners `A'ᵢ` and coefficients `cᵢ`, not all zero.
- `InducedKappaTwistedCharacterNonvanishingStatement` (module
  `Langlands.BaseChange.InducedKappaTwistedCharacterNonvanishingStatement`): for every Haar
  measure `μG` on `GL_n(F)`, some Schwartz–Bruhat function `φ` with `IsRegularSupported φ` has
  `tr(i(π)(φ) ∘ A) ≠ 0`.

The theorem `inducedKappaTwistedCharacterNonvanishingFromInputs` proves the implication.

## Proof

Fix the data of `InducedKappaTwistedCharacterNonvanishingStatement` and a Haar measure `μ`, and
write `D` for the twisted distribution `φ ↦ tr(i(π)(φ) ∘ A)`.

1. *Decomposition.* `InducedKappaTwistedTraceDecompositionStatement` gives `k`, the `ρᵢ` with
   `κ`-intertwiners `A'ᵢ`, coefficients `cᵢ` with `c_{i₀} ≠ 0`, and
   `D φ = ∑ᵢ cᵢ tr(ρᵢ(φ) ∘ A'ᵢ)`.
2. *A density.* `KappaTwistedCharacterPositiveRankLocalIntegrabilityStatement`, at the rank `n > 0` of the
   target, gives for each `i` a function `Θᵢ`, with
   `IsTwistedCharacterFunction (ρ i) (hρ i) (A' i) Θᵢ`, locally constant near every regular
   semisimple element. Put `Θ = ∑ᵢ cᵢ Θᵢ`. Each `φ Θᵢ` is integrable (a locally
   integrable function times a continuous compactly supported one,
   `LocallyIntegrable.integrable_smul_left_of_hasCompactSupport`), so
   `D φ = ∫ φ Θ dμ` (`integral_finsetSum`).
3. *A nonzero value.* The theorem `exists_twistedDistribution_test_values_of_character` (module
   `Langlands.BaseChange.TwistedCharacter.CharacterTwistTestValues`), applied to the `ρᵢ`, the
   function `g ↦ κ(det g)` (nonzero, with values in the circle) and the `A'ᵢ`, gives a test
   function `f₀` with `tr(ρᵢ(f₀) ∘ A'ᵢ) = 1` for `i = i₀` and `0` otherwise. Hence
   `D f₀ = c_{i₀} ≠ 0`. If `Θ` vanished at every regular semisimple element, then `Θ = 0`
   `μ`-almost everywhere, because the complement of the regular semisimple set is `μ`-null
   (`regularSemisimpleOpenConull`, module `Langlands.BaseChange.RegularSetOpenConull`), and
   `D f₀ = ∫ f₀ Θ dμ = 0`. So `Θ(δ) ≠ 0` at some regular semisimple `δ`.
4. *Local value.* Each `Θᵢ` is constant near `δ`, hence so is the finite sum `Θ`
   (`Filter.eventually_all`). On an open neighbourhood `U` of `δ` where `Θ = Θ(δ)`, every test
   function `φ` supported in `U` has `D φ = Θ(δ) ∫ φ dμ`, that is, `HasLocalValue μ D δ (Θ δ)`
   (module `Langlands.JacquetLanglands.LocalCharacter`).
5. *Regular support.* The regular semisimple set is open (`regularSemisimpleOpenConull`), and a
   Haar measure is finite on compact sets and positive on nonempty open sets. The Library
   theorem `exists_support_subset_ne_zero_of_hasLocalValue` (module
   `Langlands.BaseChange.TwistedTraceRegularNonvanishingReduction`) gives a test function `φ`
   supported in the regular semisimple set, the indicator of a compact open neighbourhood of
   `δ`, with `D φ ≠ 0`.

The proof does not use the irreducibility of `i(π)`.

## Sources

The argument is the one given in the Markdown of
`InducedKappaTwistedCharacterNonvanishingStatement`, steps 1–4. Step 1 there uses the linear
independence of `κ`-twisted characters on the regular set (Henniart–Herb 1995, 3.9, Corollary,
printed p. 143) to see that the combination of character functions is not identically zero on
the regular set. The Lean proof obtains this from the nonvanishing `D f₀ = c_{i₀}` of the
distribution and the nullity of the singular set, the same route as
`twistedTraceRegularNonvanishingFromLocalIntegrability` for twists by a cyclic automorphism
`σ` (module `Langlands.BaseChange.TwistedTraceRegularNonvanishingReduction`).

- G. Henniart and B. Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine
  angew. Math. 645 (2010), 41–84, source ID
  `henniart-lemaire-2010-formules-caracteres-induction-automorphe`. 2.7, printed pp. 50–51
  (local integrability); 4.10, printed p. 77 (use of the nonvanishing).
- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
  fields)*, Duke Math. J. 78 (1995), 131–192, source ID `henniart-herb-1995-induction`. 3.9,
  Theorem and Corollary, printed pp. 142–143.
