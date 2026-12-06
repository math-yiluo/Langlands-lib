# Finite character-localization filtration collapse

The theorem
`Langlands.Jacquet.Localization.filtrationCollapse.{uG,uV}` proves exactly the
closed published proposition
`Langlands.Jacquet.Localization.FiltrationCollapseStatement.{uG,uV}`.
Its group and representation-carrier universes are independent. The statement
follows from the linear equivalence `localizedSurvivingGradedEquiv`.

The proof uses the actual finite filtration, its invariant subspaces, their
successive quotients, and the actual character-localization maps. The selected
quotient can occur at any index and can itself have zero localization.

## Adjacent sequences and localization

Write `S_k = s.subrepresentation k`, `Q_i = s.gradedRepresentation i`, and
`C(ρ) = Coinvariants ρ ⊤ (θ.comp (⊤ : Subgroup G).subtype)`.

The map `filtrationStepEmbedding` includes a subrepresentation into
the ambient representation. The private `stepInclusion` is the actual
submodule inclusion for two ordered subrepresentations. Both are
intertwiners because the step actions restrict the ambient action.
Monotonicity gives an inclusion `S_i → S_(i+1)`, injective by equality of
the underlying vectors.

The private `adjacent_exact` proves that its range equals the kernel of
`s.gradedProjection i`. The latter is the actual quotient projection onto
the upper step modulo the pullback of the lower step. The submodule
quotient zero criterion identifies its kernel with the upper-step vectors
lying in the lower step. Such a vector has a unique lift to the lower step.
Together with `s.gradedProjection_surjective`, this derives the adjacent
short exact sequences from the filtration data.

The restricted character on the top subgroup is locally constant by composition with
the continuous subtype map. The normalizing subgroup is `⊥`: its inclusion
in the normalizer is automatic, and its only element is the identity,
so it preserves the character.

The imported `LocalizationExactnessProof` supplies
`map_injective_of_smooth`, `map_range_eq_ker`, and `map_surjective`.
Applied to the derived adjacent sequences, they show that the underlying
localized linear maps

```text
f_i : C(S_i) → C(S_(i+1)),
p_i : C(S_(i+1)) → C(Q_i)
```

are exact at `C(S_(i+1))`, and `p_i` is surjective. The Lean proof uses
`mapLinear`, the underlying linear map of `Localization.map`. It applies
smooth injectivity to the inclusion into the ambient representation.

If `i ≠ j`, the hypothesis that `C(Q_i)` is subsingleton makes every
upper-step vector lie in the kernel of `p_i`. Middle exactness then
makes `f_i` surjective.

## Implemented finite induction and endpoints

The theorem `localizedSurvivingStep_bijective` proves that the maps from
`C(S_(j+1))` to `C(A)` and `C(Q_j)` are both bijections. Forward induction
from the zero step shows that `C(S_k)` is subsingleton for `k ≤ j`. At
each successor index in this range, the preceding localized inclusion is
surjective. Thus the range of `f_j` is zero, so exactness makes `p_j`
injective.

Reverse induction shows that the localized inclusion from any step
`k ≥ j + 1` into `A` is surjective. The last step equals the whole
representation by `s.subrepresentation_last`. At a preceding step in
this range, a representative in the next step lifts along the
surjective localized inclusion because the intervening graded quotient
vanishes. Smooth injectivity makes the localized inclusion from step
`j + 1` into `A` a bijection.

The equivalence `localizedSurvivingGradedEquiv` composes the inverse of
that localized inclusion with `p_j`. The lemma
`localizedSurvivingGradedEquiv_mk` computes its value on the class of a
vector from `S_(j+1)`. It cancels the localized inclusion against its
inverse and returns the class of the vector's image under
`s.gradedProjection j`.

## Source, provenance, and scope

This is a derived finite-induction consequence of the published exactness
theorem and object-filtration definitions. Its proof route is the one
described on the page of the published statement.

The source context is I. N. Bernstein and A. V. Zelevinsky, *Induced
representations of reductive p-adic groups I*, Ann. Sci. ENS (4) 10 (1977),
441–472. Registered source: `bernstein-zelevinsky-1977-induced-i`.
The retained original is
`/home/taskhub/central-library/Bernstein-Zelevinsky--Induced representations of reductive p-adic groups I--1977.pdf`,
SHA256 `8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`.
PDF pages 5–6 were read: section 1.8(b), printed page 444, defines
the character-relation quotient; the paragraph preceding Proposition 1.9
and Proposition 1.9(a), printed page 445, give the compact-subgroup
condition and exactness; section 1.11 on that page describes finite
zero-to-full filtrations. No source-specific errata entry was found in
the available project and Library notes.

The single-survivor assertion is a finite-filtration consequence of
the exactness in BZ77. Its arbitrary-topological-group scope comes
from the published localization exactness proof. The conclusion concerns
complex quotient vector spaces, with no additional action or modulus
normalization. No splitting, finite-dimensionality, or additional
exactness hypothesis is introduced.

The module was checked with Lean 4.34.0 and Mathlib
`5ed2965256430c3649e86755f9576b54eca72435`. The development Lake build
and declaration inspection succeeded, with universe parameters `uG`, `uV`
and only the assumptions `propext`, `Classical.choice`, and `Quot.sound`.
