# Construction of the labels from the operators

The theorem `Langlands.Endoscopy.Tempered.inducedLabels` proves
`InducedLabelsStatement`. The proof treats one marked occurrence at a time and then
assembles the results.

**One occurrence.** Fix a marked occurrence `j` and let `c` be the inducing class
of its residual occurrence. The model `τ` of its label is irreducible
(`TraceScalarProof.model_isIrreducible`), so it is nontrivial and contains a nonzero
vector `y`. The inclusion of `τ` into the induction given by the splitting has a
retraction, so the image `ι₀ y` of `y` is nonzero.

For each element `n` of the finite normalizer choose a word representing it
(`Presentation.word_surjective`). The paired operator of `n` is then the self-map
of that word. `TraceScalarProof.exists_scalar` applies to the splitting: its
summands are admissible and irreducible, and they are pairwise inequivalent because
the counts are multiplicity-free (labels within one induction are injective) and
equivalent models have equal classes
(`TraceScalarProof.eq_of_equiv`). It gives a scalar `z n` by which the paired
operator of `n` acts on every embedding of `τ` into the induction.

**A character of the normalizer.** By the unit normalization, the natural and
composing translates and multiplicativity of the extensions in `InducedLabels.Laws`,
the paired operators form a homomorphism from the normalizer to the endomorphisms
of the induction (`PacketTable.Transfers.Operators.action`). An auxiliary lemma
shows the following. If a group homomorphism into endomorphisms acts on a nonzero
vector `v` through scalars `z n`, then `z` is a multiplicative character `χ`, and
two elements with equal operators have equal values. Applied to `ι₀ y`, it shows
that `χ` takes the value 1 wherever the paired operator is the identity. It also
shows that two elements with equal paired operators have equal values. Hence the
`permutation`, `bad` and `repeated` laws of `InducedLabels.Laws` give the three
hypotheses of `normalizerCharacter`. Its unique character `θ` of the full
component quotient satisfies `θ ∘ componentHom = χ`. Therefore the paired operator
of each `n` acts on every embedding of `τ` by `θ` at the image of `n`.

**Restriction to the residual component group.** For a residual generator
`residualGen b` the unit normalization and the `residual` law evaluate the paired
operator pointwise on induced sections as multiplication by the residual packet's
pairing at `b`. The component map sends `residualGen b` to the block inclusion of
`b` (`Presentation.componentHom_residual`). Comparing both actions on the nonzero
vector `ι₀ y` shows that `θ` restricts along the block inclusion to the character
of the inducing occurrence.

**Uniqueness and assembly.** Any other character with the eigen-property has the
same pullback `χ` along the component map, as one sees on `ι₀ y`. The uniqueness
in `normalizerCharacter` then shows that it equals `θ`. Finally the equivalence
`matchOcc` of the counts (an `InductionData`) between marked occurrences and target
occurrences assembles the unique character at each marked occurrence into the
unique labeling of target occurrences.

The argument uses Schur's lemma on the summands of the splitting directly (through
`TraceScalarProof.exists_scalar`). It does not use any character identity on the
target group, and it does not prescribe the target packet's pairing.
