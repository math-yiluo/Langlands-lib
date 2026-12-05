# The induced `κ`-twisted trace decomposition from multiplicity one

The module `Langlands.BaseChange.InducedKappaTwistedTraceDecompositionReduction` states and
proves that `InducedKappaTwistedTraceDecompositionStatement` follows from
`InducedKappaStableMultiplicityOneStatement`.

## Statement

`InducedKappaTwistedTraceDecompositionFromMultiplicityOneStatement.{u, uV}` is the implication

```text
InducedKappaStableMultiplicityOneStatement.{u, uV} →
  InducedKappaTwistedTraceDecompositionStatement.{u, uV}
```

- `InducedKappaStableMultiplicityOneStatement` (module
  `Langlands.BaseChange.InducedKappaStableMultiplicityOneStatement`): for irreducible admissible
  smooth `π_a` of the blocks of a shape `B` of `n > 0`, each with a `κ`-intertwiner, the
  normalized product induction `i(π)` has an irreducible constituent `ρ₀`, with a
  `κ`-intertwiner, of composition multiplicity one (Zelevinsky 1980, Theorem 6.1 and
  Proposition 8.4).
- `InducedKappaTwistedTraceDecompositionStatement` (module
  `Langlands.BaseChange.InducedKappaTwistedTraceDecompositionStatement`): the twisted trace
  `tr(i(π)(φ) ∘ A)` of `i(π)` with the induced operator `A = inducedKappaIntertwiner B κ hκ π A hA`
  equals `∑ᵢ cᵢ tr(ρᵢ(φ) ∘ A'ᵢ)` for finitely many pairwise inequivalent irreducible admissible
  `ρᵢ` with `κ`-intertwiners `A'ᵢ` and coefficients `cᵢ`, not all zero, for every Haar measure.

The theorem `inducedKappaTwistedTraceDecompositionFromMultiplicityOne` proves the implication.

## Auxiliary results

- `exists_eq_smul_of_character_twisted`: on an irreducible admissible representation, every
  `χ`-twisted endomorphism (`χ` with nonzero values) is a scalar multiple of a fixed nonzero one
  `A₁`. Indeed `A₁` is bijective (`bijective_of_character_twisted`), `A₁⁻¹ ∘ A` commutes with
  the action, and Schur's lemma for admissible irreducibles (`admissibleSchur_scalarEndomorphism`)
  makes it a scalar.
- `inducedKappaIntertwiner_apply_inducedKappaIntertwiner`: for characters `κ₁`, `κ₂` with
  `κ₁ κ₂ = 1` and block operators with `A₁,a ∘ A₂,a = 1`, the induced operators compose to the
  identity, by `eval_inducedKappaIntertwiner` and functoriality of `PiTensorProduct.map`.
- `inducedKappaIntertwiner_bijective`: for `κ`-intertwiners `A_a` of irreducible blocks the
  induced operator is bijective, with inverse the induced operator of `κ⁻¹` and the `A_a⁻¹`
  (which are `κ⁻¹`-intertwiners by `character_twisted_symm`).

## Proof

Fix the data of `InducedKappaTwistedTraceDecompositionStatement` and put
`χ(g) = κ(det g)`, a function with nonzero values.

1. *The representation and the operator.* Let `X = i(π)`, as the bundled smooth representation
   `((LocalFieldData.ofInstances F).normalizedProductInductionFunctor B).obj π`. It is admissible
   (`isAdmissible_normalizedProductInduced`) and of finite length
   (`irreducibleProductFiniteLength`). The induced operator `T` is `χ`-twisted
   (`inducedKappaIntertwiner_comp`) and bijective (`inducedKappaIntertwiner_bijective`).
2. *The constituent of multiplicity one.* `InducedKappaStableMultiplicityOneStatement` gives an
   irreducible `ρ₀` with a `κ`-intertwiner `A₀` and multiplicity one in `X`. The theorem
   `twistedDistribution_sub_mem_of_multiplicityOne` (module
   `Langlands.BaseChange.TwistedCharacter.CharacterTwistMultiplicityOne`) gives an admissible
   `D ≅ ρ₀` (so `D` is irreducible, `isIrreducible_of_iso`) with a nonzero `χ`-twisted `A_D`, such
   that `tr(X(φ) ∘ T) − tr(D(φ) ∘ A_D)` lies in every subspace `L` containing the twisted traces
   of the `χ`-twisted endomorphisms of the admissible irreducible subquotients of `X` not
   isomorphic to `ρ₀`.
3. *Representatives.* Let `S` be the finite set of isomorphism classes `c` in the support of
   `compositionFactors ⟨X, _⟩` that contain an admissible irreducible `τ ≇ ρ₀` with a
   `κ`-intertwiner; choose such a `τ_c` with a `κ`-intertwiner `A_c`. Fix a Haar measure `μ₀`
   and let `L` be the span of the `tr(τ_c(φ) ∘ A_c)` for `μ₀`.
4. *The span condition.* Let `D'` be an admissible irreducible subquotient of `X`, `D' ≇ ρ₀`,
   with a `χ`-twisted `A'`. If `A' = 0` its trace is `0 ∈ L`. Otherwise `D'` has positive
   multiplicity (`compositionMultiplicity_pos_iff_isSubquotient`), so its class `c` lies in `S`
   and `D' ≅ τ_c` (`irreducibleIsoClass_eq_iff_nonempty_equiv`). Transporting `A'` to `τ_c`
   preserves the trace (`twistedDistribution_eq_of_equivariant`), and the transported operator
   is `s · A_c` (`exists_eq_smul_of_character_twisted`), with trace `s · tr(τ_c(φ) ∘ A_c) ∈ L`
   (`twistedDistribution_smul`).
5. *The identity for `μ₀`.* Hence `tr(X(φ) ∘ T) = 1 · tr(D(φ) ∘ A_D) + ∑_c a_c tr(τ_c(φ) ∘ A_c)`
   for some coefficients `a_c` (`Submodule.mem_span_range_iff_exists_fun`). The family is
   indexed by `Option S`, with `none ↦ (D, A_D, 1)`, and reindexed by `Fin k`
   (`Fintype.equivFin`). Its members are pairwise inequivalent: `τ_c ≇ ρ₀ ≅ D`, and `τ_c ≅ τ_{c'}`
   forces `c = c'`. The coefficient of `D` is `1 ≠ 0`.
6. *Every Haar measure.* `GL_n(F)` is second countable
   (`LocalFieldTopology.generalLinear_secondCountableTopology`), so a Haar measure `μ` is
   `r · μ₀` for some `r ≥ 0` (`Measure.isMulLeftInvariant_eq_smul`). Twisted distributions scale
   by `r` (`twistedDistribution_smul_measure`), so the identity for `μ₀` multiplied by `r` is the
   identity for `μ`, with the same coefficients.

The argument uses no hypothesis on the characteristic of `F`. It reaches the conclusion of
steps 2–4 of the argument in the Markdown of `InducedKappaTwistedTraceDecompositionStatement` by
a different route: in place of the socle filtration and isotypic components (steps 2–3) and of
the invertible `1 × 1` multiplicity matrix of the layer containing `ρ₀` (step 4), the
constituent of multiplicity one is split off as a `T`-stable subquotient with coefficient one,
and the remaining trace is placed in the span of the `κ`-stable constituents by the dévissage
of `Langlands.BaseChange.TwistedCharacter.CharacterTwistDevissage`.

## Sources

- A. V. Zelevinsky, *Induced representations of reductive p-adic groups II. On irreducible
  representations of GL(n)*, Ann. Sci. ENS (4) 13 (1980), 165–210, source ID
  `zelevinsky-1980-induced-ii`: Theorem 6.1, printed p. 188, and Proposition 8.4, printed
  p. 196, the source of the multiplicity-one input.
- G. Henniart and B. Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine
  angew. Math. 645 (2010), 41–84, source ID
  `henniart-lemaire-2010-formules-caracteres-induction-automorphe`, 2.6–2.7: `κ`-intertwiners
  and the twisted traces `tr(π(φ) ∘ A)`.
