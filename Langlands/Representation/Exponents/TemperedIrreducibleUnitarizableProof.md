# Irreducible tempered representations are unitarizable: proof

Module `Langlands.Representation.Exponents.TemperedIrreducibleUnitarizableProof`,
namespace `Langlands.Aubert.General.RepresentedParabolic`.

`temperedIrreducibleUnitarizable` proves exactly the published proposition
`TemperedIrreducibleUnitarizableStatement.{u, v}` (module
`Langlands.Representation.Exponents.TemperedIrreducibleUnitarizableStatement`) at
arbitrary field universe `u` and representation-carrier universe `v`.
[Statement](TemperedIrreducibleUnitarizableStatement.md)

The proposition is the Corollary of VII.2.6 of David Renard, *Représentations des
groupes réductifs p-adiques*, French edition dated 9 July 2026, printed p.232 / PDF
p.238 (registered source `renard-2026-representations-groupes-reductifs-padiques`,
SHA256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`): an
irreducible tempered representation is unitary. In the Lean proposition temperedness
is `IsNormalizedExponentTempered hG π` and unitarity is the algebraic predicate
`Langlands.IsUnitarizable π.representation`, the existence of an
`InvariantPositiveForm`: a positive definite Hermitian form on the carrier preserved by
every `π(g)`.

The theorem has no hypotheses. It keeps every quantifier of the proposition: every
nonarchimedean local field `k : Type u` with its valuation, topology and Hausdorff
instances, every connected reductive `G`, the canonical point topology on `G(k)` with
the local-compactness and nonarchimedean-group instances, and every irreducible
normalized-exponent tempered smooth complex representation `π` with carrier in
universe `v`. It adds no admissibility, finite-length or central-character premise
beyond those contained in temperedness, and no standardness, presentation-existence,
Jacquet-admissibility, quotient-compactness or Iwahori-contraction premise. The Lean
check reports the axioms `propext`, `Classical.choice` and `Quot.sound`.

## The implemented proof

The proof is one application of the published implication
`temperedIrreducibleUnitarizable_of_inputs` (module
`TemperedIrreducibleDiscreteSeriesReduction`), which derives the proposition from six
published propositions, to the published proofs of these six propositions:

| Input of the implication | Published proof | Source |
| --- | --- | --- |
| `SquareIntegrableNormalizedTemperedStatement.{u, v}` | `squareIntegrableNormalizedTempered` (module `SquareIntegrableNormalizedTemperedProof`) | VII.2.1, Remark 2 |
| `LeviInductionNormalizedTemperedStatement.{u, v}` | `leviInductionNormalizedTempered` (module `LeviInductionNormalizedTemperedProof`) | VII.2.2, Lemma |
| `ArbitraryParabolicQuotientCompactStatement.{u}` | `arbitraryParabolicQuotientCompact` (module `ArbitraryParabolicQuotientCompactProof`) | compactness of `P(F)\G(F)` |
| `TemperedSquareIntegrableUnitaryPartStatement.{u, v}` | `temperedSquareIntegrableUnitaryPart` (module `TemperedSquareIntegrableUnitaryPartProof`) | VII.2.4, Lemma |
| `RationalPointFamily.RationalReductiveUnimodularityStatement.{u}` | `RationalPointFamily.rationalReductiveUnimodularity` (module `Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof`) | unimodularity of `G(F)` |
| `GroupScheme.StandardCocharacterStatement.{u}` | `GroupScheme.standardCocharacter` (module `Langlands.GroupScheme.Rational.StandardCocharacterProof`) | premise of the unimodularity statement |

The Lean term is

```
temperedIrreducibleUnitarizable_of_inputs squareIntegrableNormalizedTempered
  leviInductionNormalizedTempered arbitraryParabolicQuotientCompact
  temperedSquareIntegrableUnitaryPart RationalPointFamily.rationalReductiveUnimodularity
  standardCocharacter
```

All six proofs are used at the universes of the target, `u` for the field and `v` for
the carrier, so no universe is specialized.

The implication proceeds in two steps.

1. **The existence assertion of the Theorem.** `temperedIrreducibleDiscreteSeries_of_inputs`
   (module `TemperedIrreducibleDiscreteSeriesReduction`) applies to the first four
   inputs and gives `TemperedIrreducibleDiscreteSeriesStatement.{u, v}`. So the
   irreducible tempered `π` has an injective intertwiner `f` into the normalized
   induction `(leviInductionFunctor p l r hp hr hl hmul).obj σ`, for an actual rational
   parabolic `p`, rational Levi `l : M ⟶ P`, matching radical `r` and an irreducible `σ`
   that is square-integrable modulo the center of `M(F)` for every Haar measure.
2. **The form.** `temperedIrreducibleUnitarizable_of_discreteSeries` applies the
   published construction `temperedIrreduciblePresentationForm` (module
   `ParabolicPresentationUnitarity`), and `IsUnitarizable` is the existence of the form
   it returns. The construction follows the source argument:
   - `rationalSquareIntegrableUnimodularForm` (module `ArbitraryParabolicUnitarity`)
     builds an invariant positive form on `σ` from its square-integrable matrix
     coefficients (IV.3.2), using the unimodularity of `M(F)`, which is the
     unimodularity statement for the connected reductive group `M`;
   - `leviInductionUnimodularForm` (module `ArbitraryParabolicUnitarity`) induces it to
     an invariant positive form on the normalized induction: the form of `f₁, f₂` is
     the integral of `x ↦ ⟨f₁(x), f₂(x)⟩` against a measure on `G(F)`, positive near
     `1`, whose integral is right-invariant on functions left covariant under `P(F)`
     by its modular character (`Induction.exists_compactQuotient_measure`, built from a
     Bruhat function). Its inputs are the compactness of `P(F)\G(F)`, the
     unimodularity of `G(F)`, and the identity between the modular character of `P(F)`
     and the modulus of its action on the unipotent radical, which
     `modularCharacter_of_presentation` derives from the unimodularity of `M(F)` and a
     compatible parabolic root presentation; temperedness of `π` supplies such a
     presentation (`IsNormalizedExponentTempered.nonempty_presentation`) for a split
     component of `M`;
   - `InvariantPositiveForm.comap` restricts this form along the injective `f` to an
     invariant positive form on the carrier of `π`.

## Relation to the source proof

Renard deduces the Corollary from the Theorem of VII.2.6, the unitarity of irreducible
square-integrable representations (IV.3.2) and the preservation of unitarity by
normalized parabolic induction. The Lean proof follows the same route. For the
induction step, Renard IV.2.3, equation (IV.2.3.1) (printed pp.98–99 / PDF
pp.104–105), defines the induced form for a closed subgroup `H` with `H\G` compact by
integrating the locally constant pairing `g ↦ ⟨f₁(g), f₂(g)⟩`, which transforms under
`H` by the modulus `δ_{H\G}` (IV.2.3.2), against the positive right-invariant
functional `ν_{H\G}` of II.3.9 (printed pp.48–49 / PDF pp.54–55). The Lean
construction realizes this covariant integral, for `H = P(F)`, by integration against
the measure on `G(F)` obtained from a Bruhat function and the compactness of
`P(F)\G(F)` (`Induction.exists_compactQuotient_measure`).
