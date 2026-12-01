# The associated-Levi Jacquet comparison on actual rational points: proof

Module `Langlands.Representation.Aubert.General.RationalAssociatedLeviComparisonProof`,
namespace `Langlands.Aubert.General.RationalPointFamily`.

The type of `rationalAssociatedLeviComparison` is the entire proposition
`Langlands.Aubert.General.RationalPointFamily.RationalAssociatedLeviComparisonStatement.{u, v}`
of the module `Langlands.Representation.Aubert.General.RationalTerminalJacquet`,
at independent universes `u` and `v`. The theorem has no hypotheses of its own.
It depends on the axioms `propext`, `Classical.choice` and `Quot.sound`.
[Statement](RationalTerminalJacquet.md)
[Generic target](TerminalJacquet.md)

## What is proved

The statement quantifies over every field `k : Type u` with `ValuativeRel`,
`TopologicalSpace` and `IsNonarchimedeanLocalField`, so positive
characteristic is included, and over every connected reductive group scheme
`G` over `Spec k`, including nonsplit and non-quasi-split groups. The group is
the literal rational-point group `RationalPoint k G.X` with its canonical
evaluation topology `pointTopology`, under the `LocallyCompactSpace`,
`NonarchimedeanGroup` and `T2Space` premises for that topology. The data are an
actual maximal split torus `i` and generic cocharacter `ν`, the literal labels
`SimpleRoot i ν` with the finite enumeration `simpleRelativeRootFintype`, and
the standard families `parabolic i ν`, `levi i ν` and `unipotent i ν`. The
displayed premises are kept unchanged:

* `hStandard`, `hOrder`, `hEndpoints` and `hInter` for the standard families,
  their order, their endpoints and their intersections;
* `hRoots` for the relative root system;
* `hN` and `hZ` for the normalizer and centralizer comparisons;
* `hU` and `hM` for closedness of the standard unipotent radicals and Levis;
* `hUc` and `hUcLevi`, the compact-limit property of the standard unipotent
  radicals in `G` and of the restricted radicals inside each standard Levi;
* every linear order on `SimpleRoot i ν` and `[Fintype (Weyl i)]`;
* every Coxeter matrix `C` and Coxeter system
  `actual : ActualCoxeterSystem (torusPoints i) C` on the actual relative Weyl
  group, the normalizer of `torusPoints i` modulo its full centralizer, with
  the premises `RootLengthComparison i ν hN hZ actual`,
  `PositiveSimpleReflectionComparison i ν hN hZ actual`,
  `actualLeviWeylIdentification (torusPoints i) (levi i ν) actual`,
  `minimalityLengthCriterion actual`, `associatedSubsetLaws actual` and
  `hAssociated : actualAssociatedLeviConjugation (torusPoints i) (levi i ν) actual`.

Empty subsets of simple roots and relative rank zero are included.

The conclusion is `TerminalJacquet.AssociatedLeviComparisonStatement` at the
universes `.{u, u, max (u + 1) v}` for these families, with
`h = isSemidirectDecomposition_of_standardCocharacterStatement i ν hStandard hG hi hν`,
ambient unimodularity `standardUnipotent_isUnimodular i ν hU hUc`, the order
`standardParabolic_monotone` and `standardUnipotent_antitone`,
`IsAssociate = rootAssociation i ν hN hZ`, the Levi decompositions
`isSemidirectDecomposition_in_levi i ν hInter hG hi hν`, Levi unimodularity
`standardLeviUnipotent_isUnimodular i ν hU hM hUcLevi`, the endpoints
`standardParabolic_univ` and `standardUnipotent_univ`, `T = torusPoints i`,
the given `actual` and `hAssociated`. Written out: for every standard `I` and
every point `n` of the normalizer of `torusPoints i` whose class is
`longestRep actual I`, put `I' = associatedSubset actual I`, let `C` be the
full subcategory `TerminalJacquet.supportObjects … I` of smooth complex
representations of the group with carrier in universe `max (u + 1) v` (the
actual support category `Alg({I})`), and let `hnM` be the membership
equivalence `x ∈ levi i ν I ↔ n⁻¹ x n ∈ levi i ν I'` derived from
`hAssociated`. Then there is a natural isomorphism of functors
`C ⥤ SmoothRep ℂ (levi i ν I)`

`C.ι ⋙ StandardComplex.sharpFunctor I ⋙ r_I ≅ C.ι ⋙ r_{I'} ⋙ LeviComplex.sharpFunctor I' univ ⋙ conjugationFunctor n hnM`,

that is, `r_I(E#) ≅ Ad(n)(D̃_{M(I')}(r_{I'}(E)))` naturally in `E`. Here
`r_J` is the actual normalized Jacquet functor `jacquetFunctor (h J) (hU J)`,
`StandardComplex.sharpFunctor I` is the actual terminal cokernel of the
normalized complex at support `I`, `LeviComplex.sharpFunctor I' univ` is the
full-support terminal cokernel inside the Levi `M(I')`, and
`conjugationFunctor n hnM` sends a smooth representation `σ` of `M(I')` to the
representation `x ↦ σ(n⁻¹ x n)` of `M(I)`. The isomorphism is a complete
natural isomorphism, with inverse, on all morphisms of `C`.

No finite-length, admissibility, finite-generation, endpoint, compactness,
Coxeter, compact-limit, support, exactness or irreducibility premise is added,
and `E` is not required to be irreducible, admissible or of finite length.

## Proof

The Lean term applies a conditional reduction to seven proved theorems.

```
rationalAssociatedLeviComparisonStatement_of_published
  GroupScheme.rationalBruhat
  BruhatTits.dynamicParabolicQuotientCompact
  rationalCorrectedSurvivingSupport
  rationalCorrectedOrbitRadicalIntersectionStatement
  rationalCorrectedOrbitSquaredModulus
  rationalCorrectedGradedVanishing
  rationalCorrectedGradedTransitionStatement
```

- `rationalAssociatedLeviComparisonStatement_of_published` (module
  `RationalAssociatedLeviReduction`) proves
  `RationalAssociatedLeviComparisonStatement.{u, v}` from the seven
  propositions proved below.
  [Reduction](RationalAssociatedLeviReduction.md)
- `Langlands.GroupScheme.rationalBruhat` (module
  `Langlands.GroupScheme.Rational.RationalBruhatProof`) proves
  `RationalBruhatStatement.{u}`, the rational Bruhat decomposition over every
  field: for a maximal split torus `i` and a generic cocharacter `ν`, with
  `P = P(ν ≫ i)` the dynamic parabolic, every rational point of `G` is
  `p n q` with `p, q ∈ P(k)` and `n` a rational point of the normalizer, and
  `P(k) n P(k) = P(k) n' P(k)` exactly when `n` and `n'` have the same class in
  the relative Weyl group.
  [Bruhat decomposition](../../../GroupScheme/Rational/RationalBruhatProof.md)
- `Langlands.BruhatTits.dynamicParabolicQuotientCompact` (module
  `Langlands.BruhatTits.Parabolic.QuotientCompactProof`) proves
  `DynamicParabolicQuotientCompactStatement.{u}`: for every connected
  reductive group over a nonarchimedean local field and every cocharacter
  `χ`, both coset spaces of the rational points by the rational points of the
  dynamic parabolic `P(χ)` are compact.
  [Quotient compactness](../../../BruhatTits/Parabolic/QuotientCompactProof.md)
- `rationalCorrectedSurvivingSupport` (module
  `RationalCorrectedSurvivingSupportProof`) proves
  `RationalCorrectedSurvivingSupportStatement.{u}`: when the `j`-th
  length-ordered element `w` is minimal in `W_J w W_I`, `J = S \ s`, and `m`
  lifts `w⁻¹`, the consecutive group supports at `j` and `j + 1` are open, the
  upper one is left `P_J`-stable, and their difference is the single double
  coset `P_J m⁻¹ P_I` (`SurvivingSupportHypotheses`).
  [Surviving support](RationalCorrectedSurvivingSupportProof.md)
- `rationalCorrectedOrbitRadicalIntersectionStatement` (module
  `RationalCorrectedOrbitRadicalProof`) proves
  `RationalCorrectedOrbitRadicalIntersectionStatement.{u}`: under the same
  minimality, for `K ⊆ J` with `x ∈ M_I ↔ m⁻¹ x m ∈ M_K`, (S1) `x ∈ U_I` and
  `m⁻¹ x m ∈ P_J` imply `m⁻¹ x m ∈ U_K`, and (S2) `x ∈ M_J ∩ U_K` implies
  `m x m⁻¹ ∈ U_I`.
  [Radical intersections](RationalCorrectedOrbitRadicalProof.md)
- `rationalCorrectedOrbitSquaredModulus` (module
  `RationalCorrectedOrbitModulusProof`) proves
  `RationalCorrectedOrbitSquaredModulusStatement.{u}`: in the same situation,
  `δ_{U_I}(l) δ_{U_K}(m⁻¹ l m) = δ_Z(l)²` for `l ∈ M_I`, with
  `Z = U_I ∩ m U_K m⁻¹`.
  [Squared modulus](RationalCorrectedOrbitModulusProof.md)
- `rationalCorrectedGradedVanishing` (module
  `RationalCorrectedGradedVanishingProof`) proves
  `RationalCorrectedGradedVanishingStatement.{u, v}`: for `E` in the support
  category of `I`, a change of the support filtration of `r_I(E_J)` at the
  `n`-th length-ordered element `w` forces, for every lift `m` of `w⁻¹`, a
  standard `K ⊆ J` with `x ∈ M_I ↔ m⁻¹ x m ∈ M_K`.
  [Graded vanishing](RationalCorrectedGradedVanishingProof.md)
- `rationalCorrectedGradedTransitionStatement` (module
  `RationalCorrectedGradedTransitionProof`) proves
  `RationalCorrectedGradedTransitionStatement.{u, v}`: for `E` in the support
  category, a lift `m` of `w⁻¹` and `K` as above, there are surjections
  `β_s` from step `i + 1` of `r_I(E_{S \ s})` onto `Ad(m)(r_K(E))`, for the
  surviving `s`, with kernel exactly step `i` and compatible with the actual
  transitions of the complex.
  [Graded transitions](RationalCorrectedGradedTransitionProof.md)

The universe arguments are explicit: the five structural inputs are used at
`u`, the two graded inputs and the reduction at `u, v`.

## Route of the reduction

The reduction is described in full in the Markdown of
`RationalAssociatedLeviReduction`, `AssociatedLeviLongestRep`,
`AssociatedLeviSurvivingStep`, `AssociatedLeviSupport` and
`AssociatedLeviDescent`. In outline:

1. `rationalAssociatedGradedExactnessStatement_of_targets` turns graded
   vanishing and graded transitions into exactness of the associated graded
   differentials of the degree filtration of `r_I` of the complex at every grade
   above `associatedGrade actual I`, through
   `TerminalJacquet.associatedGradedExactnessTarget_of_targets`: surjectivity
   into the terminal degree
   (`JacquetComplex.gradedDifferential_surjective_top_of_leftDescentSet_eq`,
   with the Coxeter facts of `AssociatedLeviDescent`), injectivity in degree
   zero and exactness below it (`gradedDifferential_injective_zero`,
   `gradedDifferential_range_eq_ker`).
2. `rationalAssociatedLeviComparisonStatement_of_inputs` instantiates
   `TerminalJacquet.associatedLeviComparisonStatement_of_inputs` at the actual
   families. It derives σ-compactness from
   `reductiveRationalPoint_secondCountable`, compactness of every `P_J \ G`
   from quotient compactness (`compactSpace_leftQuotient_parabolic`), the
   Bruhat cover `IsBruhatCover (torusPoints i) (P_∅) (P_I)` from the rational
   Bruhat decomposition, `hEndpoints` and `hOrder`
   (`isBruhatCover_standard`), and, for each lift `n` of `longestRep actual I`,
   the surviving-support hypotheses, (S1), (S2) and the squared modulus at the
   grade `associatedGrade actual I`, whose length-ordered element is
   `(longestRep actual I)⁻¹` (`rankOrderedElement_associatedGrade`). The
   membership equivalence `x ∈ M(I) ↔ n⁻¹ x n ∈ M(I')` is derived from
   `hAssociated`.
3. `JacquetComplex.associatedLeviComparison_of_longestRep` and
   `associatedLeviComparison_of_survivingStep` identify `r_I(E#)` with the
   natural cokernel of `r_I` of the incoming differential
   (`StandardComplex.jacquetSharpCokernelIsoOn`). Put
   `i₀ = associatedGrade actual I` and `s₀ = associatedCoordinate actual I`,
   the removed-root set `S \ I'` of the terminal degree. The Coxeter facts of
   `AssociatedLeviSupport` show that the modified support of `s₀` is empty at
   `i₀`, that every other coordinate of the terminal degree and every
   coordinate of the degree below have empty modified support at `i₀ + 1`,
   and that `w` is minimal in its double coset. With the Bruhat cover and the
   graded exactness of step 1, step `i₀ + 1` of the coordinate `s₀` maps
   bijectively onto the cokernel (`cokernelCoordinate_injective`,
   `cokernelCoordinate_surjective`): every grade above `i₀` dies in the
   cokernel. The graded map `CorrectedFiltration.stepGradedMap` of that step,
   with the natural orbit Jacquet data `naturalOrbitJacquetData` (module
   `CorrectedOrbitJacquetNatural`), is a natural bijection onto
   `Ad(n)(r_{I'}(E))`; step `i₀` is zero. This identifies `r_I(E#)` with
   `Ad(n)(r_{I'}(E))`. Finally `LeviComplex.sharpFunctorUnivIso` (module
   `RationalFixedLeviComparisonProof`) identifies the full-support Levi
   cokernel `LeviComplex.sharpFunctor I' univ` of the Levi `M(I')` with the
   identity functor of `SmoothRep ℂ (levi i ν I')`. Its inverse, whiskered on
   the right by `conjugationFunctor n hnM` and on the left by `C.ι ⋙ r_{I'}`,
   inserts the Levi cokernel on `M(I')` between `r_{I'}` and `Ad(n)`. The
   result is the stated composite `Ad(n)(D̃_{M(I')}(r_{I'}(E)))`.

The comparison maps are built as natural transformations and their components
are shown bijective, so the isomorphism is natural on every morphism of the
support category; no pointwise choice is made. The premises
`minimalityLengthCriterion actual` and `associatedSubsetLaws actual` of the
statement are not used by the proof; the Coxeter facts it needs are proved in
`AssociatedLeviSupport` and `AssociatedLeviDescent` from `actual`.

## Transitive dependencies

The account below concerns the set of constants reachable from
`rationalAssociatedLeviComparison` by repeatedly following the constants that
occur in types and values (including proofs of theorems, constructors of
inductive types and recursor rules). It was computed in the Lean environment of
the Library with the module above. The set has 230,443 constants from 11,342
modules; 7,661 of these modules are in `Langlands`, 447 of them under
`Langlands.Representation`. Every constant of the set other than the theorem
itself is reachable from one of its eight direct dependencies: the reduction
and the seven inputs above. The largest of these sets is that of
`rationalCorrectedGradedVanishing`. The constants not reachable from it are
1,257 constants of 110 modules: 1,167 constants of 83 modules of `Langlands`
and lemmas of `Init` and Mathlib (finite sets, lists, Coxeter inversions,
preadditive and abelian category theory, kernels and cokernels). The 83
modules are those of the reduction route and of the structural inputs:

* the modules `AssociatedCokernelTransport`, `AssociatedLeviDescent`,
  `AssociatedLeviLongestRep`, `AssociatedLeviSupport`,
  `AssociatedLeviSurvivingStep`, `Complex`, `CorrectedDegreeFiltration`,
  `CorrectedFiltration`, `CorrectedFiltrationNatural`,
  `CorrectedFiltrationStatements`, `CorrectedGradedContraction`,
  `CorrectedGradedExactness`, `CorrectedGradedInterface`,
  `CorrectedGradedNatural`, `CorrectedGradedReduction`,
  `CorrectedGradedTopSurjectivity`, `CorrectedOrbitJacquet`,
  `CorrectedOrbitJacquetNatural`, `EqualCentralizerHaarBalance`, `Initial`,
  `JacquetCokernelTransport`, `JacquetCutDiagram`, `LeviComplex`,
  `Naturality`, `Parabolic`, `RankOneLongestLiftNormalization`,
  `RationalAlternatingOperator`, `RationalAssociatedLeviComparisonProof`,
  `RationalAssociatedLeviReduction`, `RationalCorrectedFiltrationTargets`,
  `RationalCorrectedGradedReduction`, `RationalCorrectedGradedTransitionProof`,
  `RationalCorrectedOrbitBalanceModels`, `RationalCorrectedOrbitCentralizers`,
  `RationalCorrectedOrbitConditionalBalance`,
  `RationalCorrectedOrbitHaarAdapter`, `RationalCorrectedOrbitModulusProof`,
  `RationalCorrectedOrbitModulusTarget`, `RationalCorrectedOrbitRadicalProof`,
  `RationalCorrectedOrbitRadicalTarget`, `RationalCorrectedOrbitRealization`,
  `RationalCorrectedSurvivingSupportProof`, `RationalFixedLeviComparisonProof`,
  `RationalPointFamily`, `RationalStandardComplex`, `RationalTerminalJacquet`,
  `StandardComplex`, `Terminal`, `TerminalCokernelTransport` and
  `TerminalJacquet` of `Langlands.Representation.Aubert.General`;
* the modules `ActualCutComplex`, `BooleanIntervalComplex`,
  `CutDiagramEquivalence`, `FilteredCutDiagram`, `FiniteProductCoinvariants`,
  `RankOrderedSupports`, `SignedCutComplex`, `SubgroupComplex`,
  `SubgroupComplexNaturality`, `SubgroupInitialTerm`, `SubgroupTransition` and
  `TwoSidedSupport` of `Langlands.Representation.Aubert`;
* `Category.Abelian`, `Category.Basic`, `Category.NaturalCokernel`,
  `Filtration.Definitions`, `Filtration.ExactSmoothTransport`,
  `Filtration.FiniteFilteredCokernel`, `Filtration.FiniteFilteredExactness`,
  `Filtration.OneStep`, `Induction.SplitKernelValueIntegral`,
  `Jacquet.Localization` and `Jacquet.LocalizationTransition` of
  `Langlands.Representation`;
* `RelativeWeylAssociatedSubsetEquiv`, `RelativeWeylAssociatedSubsetProof`,
  `RelativeWeylIndexing`, `RelativeWeylIndexingTargets`,
  `RelativeWeylLongestProof`, `RelativeWeylLongestSurvivorProof` and
  `RelativeWeylSolomonProof` of `Langlands.Group`;
* `GroupScheme.Dynamic.EqualCentralizerDeterminantBalance`,
  `GroupScheme.Rational.CocharacterCentralizerPointDetection` and
  `GroupScheme.Rational.StandardRelativeWeylGenerationProof` of `Langlands`.

None of these 1,257 constants lies in a module of
`Langlands.Representation.Classification`, and none has a name containing
`Classification`, `classification`, `Mackey`, `GeometricFiltration`,
`geometricTerm`, `GeometricTerm`, `Adjoint`, `adjoint`, `Adjunction`,
`adjunction`, `Frobenius`, `LinearIndependent`, `linearIndependent` or
`ndependen`. So every classification, character-independence, geometric and
adjointness result reached below is also reached from
`rationalCorrectedGradedVanishing`, and is recorded in its Markdown and in
those it cites. Reachability from graded vanishing does not mean that only
graded vanishing uses a result. For each result named below, a separate path
search was run from each of the eight direct dependencies, and the sections
below say which of them reach it and through which declarations.
[Graded vanishing ledger](RationalCorrectedGradedVanishingProof.md)
[Jacquet vanishing ledger](RationalSupportCategoryJacquetVanishingProof.md)
[Association ledger](RationalCuspidalSupportAssociationProof.md)
[Extraction ledger](RationalCuspidalJacquetFactorProof.md)

### Classification

No classification of the smooth complex representations of the rational-point
group is used. No reachable constant has a name containing
`LanglandsClassification`, `LanglandsQuotient`, `Tempered`, `tempered` or
`Zelevinsky`. The only module of `Langlands.Representation.Classification`
that is reached is `SupercuspidalSupport`, and from it only the generic
subquotient lemmas `SmoothRep.IsSubrepresentation.isSubquotient`,
`SmoothRep.IsQuotient.isSubquotient`, `SmoothRep.isSubquotient_iff_exists`,
`SmoothRep.IsSubquotient.of_iso_right`, `SmoothRep.hom_hom_injective` and
`SmoothRep.hom_hom_surjective`, all reached only through
`rationalCorrectedGradedVanishing` (by the support-category Jacquet vanishing
it applies). The reachable constants of `Langlands` whose names contain
`Classification` or `classification` are, apart from statements and auxiliary
lemmas:

* structural classifications of algebraic groups and root data:
  `Langlands.GroupScheme.localRankOneClassification`,
  `Langlands.GroupScheme.absolutelyAlmostSimpleCartanClassification`,
  `Langlands.LinearAlgebra.finiteCartanClassification` and
  `Langlands.GroupScheme.splitHighestWeightClassification` (irreducible
  finite-dimensional algebraic representations of a split pinned group scheme
  by dominant highest weight), reached only through
  `rationalCorrectedGradedVanishing`;
* `Langlands.GroupScheme.RelativeRoot.commutativeVectorClassification`
  (commutative vector subgroups), reached through
  `rationalCorrectedSurvivingSupport`, `rationalCorrectedGradedVanishing` and
  `rationalCorrectedGradedTransitionStatement`;
* the two propositions on Cartan double cosets
  `Langlands.Plancherel.RenardCartan.HasSameCompactLeviClassification` and
  `Langlands.Plancherel.RenardCartan.HasSpecialCompactValuationClassification`,
  reached only through `rationalCorrectedGradedVanishing`.

None of these classifies smooth complex representations of the rational-point
group.

### Character independence

No theorem on linear independence of characters of smooth representations is
used. The character-independence theorems reached are Mathlib's
`linearIndependent_monoidHom` (Dedekind: for a source with `MulOneClass` and a
codomain `L` that is a commutative ring with `IsDomain`, the monoid
homomorphisms into `L` are linearly independent over `L` as functions) and its
specializations `linearIndependent_algHom_toLinearMap` and
`linearIndependent_toLinearMap` (for a commutative semiring `R`, an
`R`-algebra `A` and an `R`-algebra `B` that is a commutative ring with
`IsDomain`, the `R`-algebra homomorphisms `A → B`, as `R`-linear maps, are
linearly independent over `B`). They are reached from
`GroupScheme.rationalBruhat`, `BruhatTits.dynamicParabolicQuotientCompact`,
`rationalCorrectedSurvivingSupport`, `rationalCorrectedOrbitSquaredModulus`,
`rationalCorrectedGradedVanishing` and
`rationalCorrectedGradedTransitionStatement`, and not from the reduction or
from `rationalCorrectedOrbitRadicalIntersectionStatement`. Their uses are in
the algebraic-group structure theory: density of rational points
(`GroupScheme.reductiveRationalPointDensity`, through
`GroupScheme.TorusDensity.exists_lev_conjFamily_ne_zero`), used by the
Bruhat decomposition and by quotient compactness; and, for the squared
modulus, the separable cocharacter datum
`GroupScheme.CocharacterDatum.IsDatum.exists_of_isSeparable` through Mathlib's
`Finite.algHom`. The other independence results reached are algebraic
(character units of a group scheme, simple relative roots, Galois descent of
functions, weight spaces), as recorded in the ledgers cited above.

### Geometric lemma (Renard VI.5.1)

The full geometric filtration is reached only through
`rationalCorrectedGradedVanishing`, by the extraction step of the association
theorem behind support-category Jacquet vanishing. It is reached through
`exists_pointInducedJacquetGeometricFiltration` (module
`RationalInducedJacquetGeometricFiltration`) and
`Langlands.Geometric.closedSubgroupMackeyFiltration` (Bernstein–Zelevinsky
1977, 5.2: for two closed subgroups `P`, `Q` of a nonarchimedean locally
compact Hausdorff σ-compact group and a supplied finite ordering of the
double cosets `P \ G / Q` whose initial unions are open, the support
filtration of compact induction from `P` restricted to `Q` has the conjugated
compact inductions of the orbits as its natural graded pieces, for all smooth
complex representations of `P`). The path search finds neither from the
reduction or from any of the other six inputs. Neither has an admissibility
or length condition; their scopes are given in the graded vanishing ledger.
No reachable constant has a name containing `GeometricLemma` or
`geometricLemma`.

### Single-orbit section extension

A single-orbit result is used independently by three of the direct
dependencies: `Langlands.Geometric.closedOrbitSectionExtension` (module
`Langlands.Representation.Geometric.OrbitSectionExtensionProof`, statement
`Langlands.Geometric.ClosedOrbitSectionExtension`). Let `G` be a
nonarchimedean locally compact Hausdorff σ-compact group, `P` and `Q` closed
subgroups and `w ∈ G`. Let `U` be an open set of `P \ G` that contains the
orbit `cosetOrbit P Q w = {P w⁻¹ q : q ∈ Q}` and in which this orbit is
closed. For every smooth complex representation `A` of `P`, every section `g`
of the compact induction to `Q`, from the orbit stabilizer
`orbitStabilizer P Q w`, of `A` composed with `stabilizerToInducing P Q w`
then extends to a section `f` of the compact induction of `A` from `P` to `G`. The support of `f` lies in `U`, and `f(w⁻¹ q) = g(q)` for all `q ∈ Q`.
This concerns one orbit that is closed relative to an open set; it is not a
filtration of the whole restriction.

It gives the surjectivity `Langlands.Geometric.OpenOrbitSupportPair.restriction_surjective`
of restriction to the orbit, hence the natural isomorphism
`OpenOrbitSupportPair.quotientIso` from the quotient of two consecutive
supports onto the orbit piece (module
`Langlands.Representation.Geometric.OpenSupportOrbitQuotient`) and its smooth
form `OpenOrbitSupportPair.smoothQuotientIso` (module
`Langlands.Representation.Aubert.CorrectedSupportOrbitQuotient`). Through
`CorrectedFiltration.orbitRestriction` and
`CorrectedFiltration.stepRestriction` (module `CorrectedGradedReduction`),
this is the restriction of step `i + 1` to the new cell `P_J m⁻¹ P_I`. The
path search finds the following routes to it:

* the reduction: `JacquetComplex.associatedLeviComparison_of_survivingStep`
  (module `AssociatedLeviSurvivingStep`) builds the natural map
  `JacquetComplex.gradedNat` from `CorrectedFiltration.stepGradedMap`, and
  `JacquetComplex.gradedNat_app_bijective` invokes
  `CorrectedFiltration.stepGradedMap_surjective`;
* `rationalCorrectedGradedTransitionStatement`: through
  `rationalCorrectedGradedTransitionStatement_of_inputs`, the assembly
  `CorrectedFiltration.correctedGradedTransitionTarget_of_orbitData` (module
  `CorrectedGradedReduction`) takes the surjections `β_s` to be
  `stepGradedMap` and proves them surjective by `stepGradedMap_surjective`;
* `rationalCorrectedGradedVanishing`: through
  `CorrectedFiltration.step_succ_eq_of_orbitPiece_mem_relations` (module
  `CorrectedOrbitVanishing`), which uses `stepRestriction`.

In the reduction, the graded map `stepGradedMap` of the surviving step, with
the orbit Jacquet data of `CorrectedOrbitJacquet` and
`CorrectedOrbitJacquetNatural` and the integration map
`Induction.splitKernelValueIntegral` (module
`Induction.SplitKernelValueIntegral`), identifies the Jacquet module of the
single surviving orbit piece with `Ad(n)(r_{I'}(E))`.

### Adjointness

Only first adjointness is used, and only through
`rationalCorrectedGradedVanishing`:
`Langlands.Aubert.General.FirstAdjointness.equiv`, for a semidirect
decomposition `P = M ⋉ U` with closed `U` satisfying `IsUnimodularModulus` in
a locally compact nonarchimedean group, identifying intertwiners from a smooth
representation into a normalized induction with intertwiners from its
normalized Jacquet module, with independent group and carrier universes and
no finite-length or quotient-compactness condition. It is reached by
`JacquetCommonConstituent.of_nontrivial_jacquet` and by the cuspidal
embedding, as recorded in the Jacquet vanishing ledger. No reachable constant
has a name containing `SecondAdjoint` or `secondAdjoint`.

## Source

Anne-Marie Aubert, Erratum to "Dualité dans le groupe de Grothendieck de la
catégorie des représentations lisses de longueur finie d'un groupe réductif
p-adique", Trans. Amer. Math. Soc. 348 (1996), 4687–4690
(`aubert-1996-duality-erratum`, SHA256
`d76b3ef9ea2310d1a3129da990c1abd6c304027e3e939a5a1f06c666978c145f`),
printed p.4690, Remark (1), display (**), with the double-coset correction of
D. Ban and C. Jantzen, "The Langlands quotient theorem for finite central
extensions of p-adic groups II: intertwining operators and duality", Glasnik
Mat. 51(71) (2016), 153–163 (`ban-jantzen-2016-duality`, SHA256
`7885375b64f6146a16d2b7807447bb913e411bf73735877aca2d62f80dd4dac4`),
Section 4. The Jacquet vanishing input behind graded vanishing is Renard,
Propositions VI.5.3 (i) and VI.7.3
(`renard-2026-representations-groupes-reductifs-padiques`), as cited in the
Markdown of `rationalSupportCategoryJacquetVanishing`.

The Lean route follows the corrected argument: the retained cokernel
`r_I(E#)` is filtered by the two-sided modified support filtration, every
graded piece above the grade of `(longestRep I)⁻¹` is exact in the graded
complex and so dies in the cokernel, and the surviving cell identifies the
cokernel with `Ad(n)(r_{I'}(E))`. The inverse of the identification of the
full-support Levi cokernel of `M(I')` with the identity then inserts that
cokernel on `M(I')`, after `r_{I'}` and before `Ad(n)`, which gives
`Ad(n)(D̃_{M(I')}(r_{I'}(E)))` in the order of display (**). The statement is
stronger than display (**), which compares
objects: it gives a natural isomorphism on the full support category for every
lift `n`. The proof uses no Grothendieck-group expansion, no finite length of
`E`, and neither Aubert's Proposition 3.2 nor its original application.
