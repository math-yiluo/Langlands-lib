# Exactness detection on the actual rational-point support categories: proof

Module `Langlands.Representation.Aubert.General.RationalSupportCategoryExactnessDetection`,
namespace `Langlands.Aubert.General.RationalPointFamily`.

The type of `rationalSupportCategoryExactnessDetection` is the entire
proposition
`Langlands.Aubert.General.RationalPointFamily.RationalSupportCategoryExactnessDetectionStatement.{u, v}`
of the module `Langlands.Representation.Aubert.General.RationalSupportCategoryTargets`
at independent universes `u` and `v`. The theorem has no parameters outside
the proposition. It depends on the axioms `propext`, `Classical.choice` and
`Quot.sound`.
[Statement](RationalSupportCategoryTargets.md)

## What is proved

The statement quantifies over every field `k : Type u` with `ValuativeRel`,
`TopologicalSpace` and `IsNonarchimedeanLocalField`, and every connected
reductive group scheme `G` over `Spec k` (`hG`). The group is the literal
rational-point group `RationalPoint k G.X` with the canonical evaluation
topology `pointTopology`, together with the `LocallyCompactSpace`,
`NonarchimedeanGroup` and `T2Space` premises for that topology. The statement
also takes an actual maximal split torus `i` (`hi`) and a generic cocharacter
`ν` (`hν`). Its premises are `hStandard` and `hInter` for the standard
families and their intersections, `hRoots` for the relative root system, `hN`
and `hZ` for the normalizer and centralizer comparisons, and `hU` and `hM`
for closedness of the actual standard unipotent radicals and Levis. The labels
are the literal `SimpleRoot i ν`, with the finite enumeration
`simpleRelativeRootFintype i hRoots hi.isSplitSubtorus.1 ν`, and the families
are the actual `parabolic i ν`, `levi i ν` and `unipotent i ν`.

Let `I` be a finite subset of `SimpleRoot i ν`, possibly empty. Let `A`, `B`
and `C` be smooth complex representations of `RationalPoint k G.X` on
carriers in universe `max (u + 1) v`, and let `f : A ⟶ B` and `g : B ⟶ C` be
actual equivariant maps. Suppose that `B` lies in the actual support category
`Alg({I})` (`IsInSupportCategory` with the association
`rootAssociation i ν hN hZ`). The objects `A` and `C` are arbitrary. Then
`Function.Exact (SmoothRep.hom f) (SmoothRep.hom g)` holds if and only if, for
every finite `J` and every rational point `n` with
`rootAssociation i ν hN hZ I J n` and
`∀ x, x ∈ levi i ν J ↔ n⁻¹ * x * n ∈ levi i ν I`, the images of `f` and `g`
under the actual normalized Jacquet functor
`jacquetFunctor (h J) (hU J)` along the standard Levi `levi i ν J` form an
exact pair of linear maps. Here `h` is
`isSemidirectDecomposition_of_standardCocharacterStatement i ν hStandard hG hi hν`.

The statement does not assume `f ≫ g = 0`; the converse direction proves it.
The scope includes positive characteristic, nonsplit and non-quasi-split
groups, empty simple-root sets and relative rank zero. The statement has no
finite-length, admissibility, finite-generation, exactness, compactness,
endpoint or compact-limit premise, and the proof adds none.

## Proof

The Lean term applies the conditional reduction to the zero-detection
theorem.

```
rationalSupportCategoryExactnessDetection_of_zeroDetection
  rationalSupportCategoryZeroDetection
```

- `rationalSupportCategoryExactnessDetection_of_zeroDetection` (module
  `Langlands.Representation.Aubert.General.RationalSupportCategoryExactnessReduction`)
  proves
  `RationalSupportCategoryZeroDetectionStatement.{u, v} →
  RationalSupportCategoryExactnessDetectionStatement.{u, v}`.
  [Reduction](RationalSupportCategoryExactnessReduction.md)
- `rationalSupportCategoryZeroDetection` (module
  `Langlands.Representation.Aubert.General.RationalSupportCategoryZeroDetection`)
  proves `RationalSupportCategoryZeroDetectionStatement.{u, v}` with no
  hypothesis. [Zero detection](RationalSupportCategoryZeroDetection.md)

Both propositions are used at the same universes `u` and `v`. The steps of the
combined argument are as follows. Below, `r_J` is
`jacquetFunctor (h J) (hU J)`, and a *detecting pair* `(J, n)` is one with the
root association from `I` to `J` and the Levi equivalence displayed above.

1. **Setting.** The reduction introduces all the data of the target and
   installs the instances that the target installs: the affine instance from
   `hG.isAffineHom`, the monomorphism instance from `hi.isSplitSubtorus.mono`,
   `pointTopology` and `simpleRelativeRootFintype`. It applies the generic
   theorem
   `Langlands.Aubert.General.ExactnessDetection.supportCategoryExactnessDetection_of_zeroDetection`
   (module `SupportCategoryExactnessReduction`) at the universes `u`, `u` and
   `max (u + 1) v`, to the same families, decompositions, closedness proofs
   and association as the target. That theorem has two inputs: every
   standard unipotent subgroup is a limit of compact subgroups, and zero
   detection.
   [Generic reduction](SupportCategoryExactnessReduction.md)
2. **Compact limits.** For every finite `J`,
   `standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement`
   (module `RationalUnipotentRegularity`) proves that `unipotent i ν J` is a
   limit of compact subgroups, from the displayed `i`, `ν`, `hStandard`, `hG`,
   `hi` and `hν`. Its proof goes through
   `Langlands.BruhatTits.dynamicUnipotentCompactOpenContainment` and
   `Langlands.BruhatTits.dynamicUnipotent_isLimitOfCompactSubgroups`.
3. **Full exactness of `r_J`.** Under the compact-limit property,
   `Langlands.Aubert.General.jacquetFunctor_map_isShortExact` (module
   `AlternatingOperator`) shows that `r_J` sends every short exact sequence
   of smooth representations, of any length, to a short exact sequence. It
   applies `Langlands.Jacquet.Localization.characterLocalizationExactness` to
   the trivial character; the normalization changes the action, not the
   underlying maps. From this, `map_injective` and `map_surjective` show that
   `r_J` preserves injective and surjective maps, using the cokernel and
   kernel sequences of the map.
4. **Forward direction.** `ExactnessDetection.map_exact` shows that a functor
   preserving short exact sequences preserves every exact pair, not only short
   exact sequences. Write `f` as `imageProjection f ≫ imageι f` and `g` as
   `imageProjection g ≫ imageι g`. Exactness of `(f, g)` makes
   `image f → B → image g` short exact. Its image under `r_J` is short exact,
   `r_J` of `imageProjection f` is surjective and `r_J` of `imageι g` is
   injective. Together these give exactness of `(r_J f, r_J g)`.
5. **Converse: the complex condition.** Assume that `(r_J f, r_J g)` is exact
   for every detecting pair. The image of `f` is a subrepresentation of `B`,
   so it lies in `Alg({I})` by `IsInSupportCategory.of_isSubquotient`. For
   each detecting pair, every element of `r_J(image f)` comes from `r_J(A)`,
   because `r_J` of `imageProjection f` is surjective. Hence `r_J` of
   `imageι f ≫ g` vanishes, since `r_J g ∘ r_J f = 0` by exactness.
   `eq_zero_of_jacquet` concludes `imageι f ≫ g = 0`. It applies zero
   detection to the image of `imageι f ≫ g`. This image is a quotient of
   `image f`, so it lies in `Alg({I})` by `IsInSupportCategory.of_isSubquotient`.
   Its Jacquet modules vanish because `r_J` preserves the injectivity of
   `imageι` and the surjectivity of `imageProjection` for the map
   `imageι f ≫ g`, whose image under `r_J` is zero. Therefore `f ≫ g = 0`.
6. **Converse: exactness.** The map `g` descends to
   `cokernelDesc f g : cokernel f ⟶ C`, and `cokernel f` is a quotient of `B`,
   so it lies in `Alg({I})`. For each detecting pair, `r_J` of the descended
   map is injective. Indeed, `r_J` of the projection `cokernelπ f` is
   surjective, `(r_J f, r_J (cokernelπ f))` is exact by step 4, and
   `(r_J f, r_J g)` is exact by assumption. `injective_of_jacquet` then shows
   that the descended map is injective. It applies zero detection to its
   kernel, a subrepresentation of `cokernel f`, whose Jacquet modules vanish
   because `r_J` preserves the injection of the kernel and the composite with
   the descended map is zero. Injectivity of the descended map gives
   `ker g ⊆ range f`, and `f ≫ g = 0` gives the reverse inclusion.
7. **Zero detection.** The theorem `rationalSupportCategoryZeroDetection`
   proves that a member of `Alg({I})` whose `r_J` vanish for all detecting
   pairs is zero. Its proof applies
   `rationalSupportCategoryZeroDetection_of_cuspidalFactors` to
   `rationalCuspidalJacquetFactorExtraction`. It argues by contradiction: a
   nonzero member has an irreducible subquotient `π`
   (`SmoothRep.exists_isIrreducible_isSubquotient_of_nontrivial`, with no
   finite-length hypothesis), and `π` lies in `Alg({I})`. Irreducible Jacquet
   detection, derived from the cuspidal Jacquet-factor extraction, gives a
   detecting pair with `r_J(π)` nonzero. The extraction uses the geometric
   filtration of `r_J(i_I σ)` and the exclusion of cuspidal subquotients of
   proper inductions inside a Levi. On the other hand, exactness of `r_J`
   (`jacquet_subsingleton_of_isSubquotient`) makes `r_J(π)` zero, since the
   Jacquet modules of the member vanish. The zero-detection page describes
   this argument in detail.

So the only representation-theoretic inputs are the full exactness of the
actual normalized Jacquet functors, the closure of `Alg({I})` under
subquotients and the zero-detection theorem, all proved in the Library. No
short exact extension, homology comparison or faithfulness statement is
assumed.

## Transitive dependencies on classification, character independence, the geometric lemma and adjointness

The dependencies were determined from closures under the constants occurring
in types and values, together with the constructors of the inductive types
reached, as on the zero-detection page.

| Root declaration | Constants in its closure |
|---|---|
| `rationalSupportCategoryExactnessDetection` | 228664 |
| `rationalSupportCategoryZeroDetection` | 228632 |
| `rationalSupportCategoryExactnessDetection_of_zeroDetection` | 62396 |

The closure of the theorem is the union of the theorem itself and the closures
of its two constituents. Exactly 32 of its constants lie outside the closure
of `rationalSupportCategoryZeroDetection`: the theorem itself and 31
constants of the closure of the reduction. They are the following.

- The statements `RationalSupportCategoryExactnessDetectionStatement`
  and `Langlands.Aubert.General.SupportCategoryExactnessDetectionTarget`.
- The reductions `rationalSupportCategoryExactnessDetection_of_zeroDetection`,
  `ExactnessDetection.supportCategoryExactnessDetection_of_zeroDetection`
  and the theorem `rationalSupportCategoryExactnessDetection` itself.
- The helpers of the module `SupportCategoryExactnessReduction`, all in the
  namespace `Langlands.Aubert.General.ExactnessDetection`: `MapsShortExact`,
  `imageProjection` (with three auxiliary proofs),
  `imageProjection_surjective`, `imageProjection_imageι`, `map_injective`,
  `map_surjective`, `map_comp_apply`, `map_exact`, `cokernelDesc` (with two
  auxiliary proofs), `jacquet_map_zero`, `injective_of_jacquet` and
  `eq_zero_of_jacquet`.
- Constructions of the module `Langlands.Representation.Category.Subquotients`:
  `SmoothRep.image`, `SmoothRep.imageι`, `SmoothRep.cokernel`,
  `SmoothRep.cokernelπ`, `SmoothRep.IsSubrepresentation`,
  `SmoothRep.IsSubrepresentation.isSubquotient`, `SmoothRep.IsQuotient`,
  `SmoothRep.IsQuotient.isSubquotient`,
  `SmoothRep.subrepresentation_isSubrepresentation` and
  `SmoothRep.quotient_isQuotient`.

None of these 32 constants is a classification, character-independence,
geometric-lemma or adjointness result. They are statements, the exactness
reduction and the image, cokernel, subrepresentation and quotient
constructions on smooth representations. Every other constant of the closure
of the reduction, including `jacquetFunctor_map_isShortExact`,
`characterLocalizationExactness`, `IsInSupportCategory.of_isSubquotient`,
`Langlands.smoothSubquotientTransitivity` and the compact-limit chain of
step 2, already lies in the closure of `rationalSupportCategoryZeroDetection`.

Consequently every result of these four kinds reached by
`rationalSupportCategoryExactnessDetection` is reached by
`rationalSupportCategoryZeroDetection`, through the same declarations. The
complete account, with the scope of each result, the declaration paths, the
parts of the zero-detection proof that reach them and the six type-based
searches for character independence, is the dependency section of the
zero-detection page.
[Zero-detection ledger](RationalSupportCategoryZeroDetection.md)
In outline:

- **Langlands classification.** No declaration of the Langlands
  classification and no Bernstein decomposition is reachable. The closure of
  the theorem contains no name containing `LanglandsQuotient` or
  `LanglandsClassif`, and its only names containing "Bernstein" are internal to
  Mathlib's Schröder–Bernstein theorem for cardinals.
- **Other classification results.** These are results on algebraic groups,
  their algebraic representations and finite Cartan matrices:
  `Langlands.GroupScheme.RelativeRoot.commutativeVectorClassification`, the
  identifications used in the proof of
  `Langlands.GroupScheme.dynamicCentralizerReductive`,
  `Langlands.GroupScheme.localRankOneClassification`,
  `Langlands.GroupScheme.absolutelyAlmostSimpleCartanClassification`,
  `Langlands.LinearAlgebra.finiteCartanClassification`,
  `Langlands.GroupScheme.splitHighestWeightClassification` and the
  statements of `Langlands.GroupScheme.Reductive.SplitClassificationStatement`.
  They enter through the cuspidal Jacquet-factor extraction. The four
  general smooth-subquotient lemmas of the module
  `Langlands.Representation.Classification.SupercuspidalSupport` are also
  reached; they are not classification theorems. The scopes and paths are on
  the zero-detection page.
- **Character independence.** The independence results reached concern
  multiplicative homomorphisms into a domain (Mathlib's
  `linearIndependent_monoidHom`, with `MulOneClass G`, `CommRing L` and
  `IsDomain L`), group-like elements of a coalgebra, rational characters of
  an affine group scheme as units of its coordinate algebra
  (`Langlands.GroupScheme.CharacterUnits.linearIndependent_unit`), and the
  corresponding independence of weight spaces. None is stated for smooth
  representations of the rational-point group. All of them enter through the
  zero-detection theorem. The reduction adds only the 32 constants above,
  so the searches over the closure of the theorem find the same results.
  The closure of the reduction alone contains 99 theorems whose conclusion
  is headed by `LinearIndependent`, `LinearIndepOn`, `iSupIndep`,
  `sSupIndep`, `Finset.SupIndep`, `DirectSum.IsInternal`, `Disjoint`,
  `Pairwise` or `Set.PairwiseDisjoint`. All are general Mathlib lemmas;
  none lies in a `Langlands` namespace or concerns characters, and all lie
  in the closure of the zero-detection theorem.
- **Geometric lemma.**
  `Langlands.Aubert.General.RationalPointFamily.exists_pointInducedJacquetGeometricFiltration`,
  the geometric lemma (Renard VI.5.1) for the rational data, gives a finite
  filtration of `r_J(i_I σ)` for every smooth `σ`. It is used only inside the
  cuspidal Jacquet-factor extraction.
- **Adjointness.** First adjointness,
  `Langlands.Aubert.General.FirstAdjointness.equiv`, with the evaluation maps
  `Langlands.Jacquet.CharacterReciprocity.evaluation`, is used only through
  `Langlands.Aubert.General.hom_eq_zero_of_isCuspidalFor_of_induction` in the
  exclusion of cuspidal subquotients of proper standard inductions inside a
  Levi. The closure contains no name containing `SecondAdjoint`, and no
  second adjointness theorem is reachable. The other reachable names
  containing "adjoint" are Mathlib category-theory adjunctions used as
  infrastructure and algebraic-group notions such as the adjoint action
  `Langlands.GroupScheme.adjoint`.

Nothing from Aubert's Proposition 3.2 is used.

## Sources

The target formalizes the first sentence of the corrected proof in
A.-M. Aubert, *Erratum*, Trans. AMS 348 (1996), p. 4687
(`aubert-1996-duality-erratum`): exactness of a sequence `A → B → C` with `B`
in `Alg({I})` is detected by the normalized Jacquet functors along the
standard Levis associated to `L_I`. The source translations are in
[`SupportCategoryStatements.md`](SupportCategoryStatements.md) and
[`RationalSupportCategoryTargets.md`](RationalSupportCategoryTargets.md). This
module adds no literature claim. The theorem has type
`RationalSupportCategoryExactnessDetectionStatement` from
`RationalSupportCategoryTargets`.
