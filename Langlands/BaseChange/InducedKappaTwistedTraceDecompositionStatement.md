# The induced `κ`-twisted trace as a combination of irreducible twisted traces

The module `Langlands.BaseChange.InducedKappaTwistedTraceDecompositionStatement` states, as the
proposition `InducedKappaTwistedTraceDecompositionStatement.{u, uV}`, that the `κ`-twisted
distribution of a normalized parabolic induction of irreducible `κ`-stable representations, for
its induced operator, is a finite linear combination, with coefficients not all zero, of the
`κ`-twisted distributions of pairwise inequivalent irreducible representations. The module
states this and does not prove it.

## Statement

The data are those of `InducedKappaTwistedCharacterNonvanishingStatement`, without
`CharZero F`:

- a field `F : Type u` with `[ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]`, `n : ℕ` with `0 < n`, a block shape
  `B = (n₁, …, n_r)` of `n`, and a continuous homomorphism `κ : Fˣ →* Circle`;
- for each block `a`, a complex vector space `V a : Type uV`, an admissible irreducible
  representation `π a` of `GL_{n_a}(F)` and an endomorphism `A a` with
  `IsKappaIntertwiner κ (π a) (A a)` (`A a ≠ 0` and `π_a(g) A_a = κ(det g) A_a π_a(g)`).

Let `i(π) = (LocalFieldData.ofInstances F).normalizedProductInduced B π` be the normalized
induction from the standard upper parabolic subgroup of type `B`, admissible by
`isAdmissible_normalizedProductInduced`, and `A = inducedKappaIntertwiner B κ hκ π A hA` the
induced operator `A(f)(g) = κ(det g) (A₁ ⊗ ⋯ ⊗ A_r)(f(g))` (module
`Langlands.BaseChange.CyclicInductionInducedIntertwiner`).

The claim: there are `k : ℕ`, complex vector spaces `W i : Type (max u uV)` for `i : Fin k`,
admissible representations `ρ i` of `GL_n(F)` on `W i`, endomorphisms `A' i` and complex
numbers `c i` such that

- every `ρ i` is irreducible and `IsKappaIntertwiner κ (ρ i) (A' i)` holds;
- the `ρ i` are pairwise inequivalent (`¬ Nonempty ((ρ i).Equiv (ρ j))` for `i ≠ j`);
- `c i ≠ 0` for some `i`;
- for every Haar measure `μG` on `GL_n(F)` (Borel σ-algebra) and every Schwartz–Bruhat
  function `φ`,

  ```text
  tr(i(π)(φ) ∘ A) = ∑ᵢ cᵢ tr(ρᵢ(φ) ∘ A'ᵢ),
  ```

  both sides being `twistedDistribution` (module `Langlands.BaseChange.TwistedCharacter.Basic`).

The spaces `W i` are in `Type (max u uV)`, the universe of the space of `i(π)` (functions on
`GL_n(F)` with values in `V 1 ⊗ ⋯ ⊗ V r`), where its subquotients live.

## Argument

This is step 3 of the argument in the Markdown of `InducedKappaTwistedCharacterNonvanishingStatement`,
with step 2 for the nonzero coefficient.

1. *The operator.* Each `A_a` is bijective: its kernel and image are subrepresentations of the
   irreducible `π_a`. So `A` is bijective, with inverse
   `f ↦ (g ↦ κ(det g)⁻¹ (A₁⁻¹ ⊗ ⋯ ⊗ A_r⁻¹)(f(g)))`, and it is an isomorphism of
   `(κ ∘ det) ⊗ i(π)` onto `i(π)`.
2. *Filtration.* `i(π)` has finite length (Bernstein–Zelevinsky; in the Library,
   `IrreducibleProductFiniteLength`, module
   `Langlands.AllField.Representation.Classification.NormalizedProductFiniteLengthStatement`, proved by
   `irreducibleProductFiniteLength`). Twisting by the character `κ ∘ det` does not change which
   subspaces are subrepresentations, so the socle filtration `0 = S₀ ⊂ S₁ ⊂ ⋯ ⊂ S_m` of `i(π)` is
   also that of `(κ ∘ det) ⊗ i(π)`, and `A` maps each `S_j` onto itself. Hence
   `tr(i(π)(φ) ∘ A)` is the sum of the traces induced on the semisimple layers `S_{j+1}/S_j`.
3. *Layers.* On a layer, `A` maps the isotypic component of type `ρ` onto that of type `κρ`
   (`κρ = (κ ∘ det) ⊗ ρ`). Components with `κρ ≇ ρ` contribute zero to the trace. For a
   `κ`-stable `ρ`, fix a nonzero `κ`-intertwiner `A_ρ`; it is unique up to a scalar by Schur's
   lemma, so on the component `ρ ⊗ ℂ^μ` the operator is `A_ρ ⊗ M` and contributes
   `tr(M) tr(ρ(φ) ∘ A_ρ)`. Summing over the layers gives the displayed identity, the index set
   running over the isomorphism classes of `κ`-stable irreducible constituents.
4. *A nonzero coefficient.* By Zelevinsky's classification (Theorem 6.1) `π_a = ⟨a_a⟩` for a
   multisegment `a_a`, and `κπ_a ≅ π_a` gives `κa_a = a_a`. By Zelevinsky, Proposition 8.4,
   `ρ₀ = ⟨a₁ + ⋯ + a_r⟩` occurs in `i(π)` with multiplicity one, and it is `κ`-stable since
   `κ(a₁ + ⋯ + a_r) = a₁ + ⋯ + a_r`. Its coefficient is the single entry of the invertible
   `1 × 1` matrix `M` of the one layer containing it, so it is not zero.

The argument does not use any irreducibility of `i(π)` and no hypothesis on the characteristic
of `F`.

## Sources

- A. V. Zelevinsky, *Induced representations of reductive p-adic groups II. On irreducible
  representations of GL(n)*, Ann. Sci. ENS (4) 13 (1980), 165–210, source ID
  `zelevinsky-1980-induced-ii`. Theorem 6.1 (classification by multisegments), printed p. 188;
  Proposition 8.4, printed p. 196: for multisegments `a₁, …, a_p` the representation
  `⟨a₁ + ⋯ + a_p⟩` occurs in `⟨a₁⟩ × ⋯ × ⟨a_p⟩` with multiplicity one.
- G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
  fields)*, Duke Math. J. 78 (1995), 131–192, source ID `henniart-herb-1995-induction`. 3.9,
  printed pp. 142–143, Theorem and Corollary: the twisted characters of `κ`-stable irreducible
  representations are locally constant on the regular set and linearly independent there.
- G. Henniart and B. Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine
  angew. Math. 645 (2010), 41–84, source ID
  `henniart-lemaire-2010-formules-caracteres-induction-automorphe`. 4.10, printed p. 77, where
  the nonvanishing of the induced twisted character on the regular set is used.

## Use

`InducedKappaTwistedCharacterNonvanishingFromInputsStatement` (module
`Langlands.BaseChange.InducedKappaTwistedCharacterNonvanishingReduction`) derives
`InducedKappaTwistedCharacterNonvanishingStatement` from this statement and
`KappaTwistedCharacterPositiveRankLocalIntegrabilityStatement`.
