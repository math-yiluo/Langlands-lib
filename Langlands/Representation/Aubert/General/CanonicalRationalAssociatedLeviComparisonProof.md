# Proof of the canonical associated-Levi Jacquet comparison

Module `Langlands.Representation.Aubert.General.CanonicalRationalAssociatedLeviComparisonProof`,
namespace `Langlands.Aubert.General.RationalPointFamily`.

```lean
theorem canonicalRationalAssociatedLeviComparison :
    CanonicalRationalAssociatedLeviComparisonStatement.{u, v}
```

The type of the theorem is the entire published proposition
`Langlands.Aubert.General.RationalPointFamily.CanonicalRationalAssociatedLeviComparisonStatement.{u, v}`
of the module `Langlands.Representation.Aubert.General.CanonicalRationalComplexTargets`,
at the independent universe parameters `u` and `v`. The theorem has no
hypotheses of its own. It uses only the axioms `propext`, `Classical.choice`
and `Quot.sound`.
[Statement](CanonicalRationalComplexTargets.md)
[Generic target](TerminalJacquet.md)

## What is proved

The proposition quantifies over every field `k : Type u` with `Field`,
`ValuativeRel`, `TopologicalSpace` and `IsNonarchimedeanLocalField`, so
positive characteristic is included, and over every connected reductive group
scheme `G` over `Spec k` (`hG`), including nonsplit and non-quasi-split groups.
It also quantifies over every maximal split torus `i : T.toGrp ⟶ G` (`hi`),
every generic cocharacter `ν` (`hν`), every linear order on the actual simple
relative roots `SimpleRoot i ν` and every `Fintype` structure on the actual
relative Weyl group `Weyl i`, the normalizer of the torus points `torusPoints i`
modulo their full centralizer. The group is the literal rational-point group
`RationalPoint k G.X` with the canonical evaluation topology `pointTopology`.
Its local compactness, nonarchimedean-group and Hausdorff instances are the
published ones installed by the statement itself; no topology or structural
premise is quantified. The finite enumeration of `SimpleRoot i ν` is
`simpleRelativeRootFintype` for `relativeRootSystem k G hG T i hi`. The
subgroup families are `parabolic i ν`, `levi i ν` and `unipotent i ν`, with the
canonical structural data of the statement (`standardCocharacter`,
`standardParabolicOrder`, `standardParabolicEndpoints`,
`standardLeviIntersection`, the canonical point normalizer and centralizer
comparisons, the canonical closedness and compact-limit proofs), the canonical
root association `rootAssociation`, the Coxeter system
`canonicalCoxeterSystem hG i hi ν hν` and the associated-Levi conjugation
`canonicalAssociatedLeviConjugation hG i hi ν hν`. Empty simple-root sets and
relative rank zero are included.

The conclusion is `TerminalJacquet.AssociatedLeviComparisonStatement` at the
universes `.{u, u, max (u + 1) v}` for these data. Written out: for every
standard `I`, every point `n` of the normalizer of `torusPoints i` whose class
is the longest representative `longestRep … I`, and `I' = associatedSubset … I`
(the actual root image `w_I⁻¹(I)`), there is a natural isomorphism of functors
on the full subcategory `supportObjects … I` of smooth complex representations
with carrier in `Type (max (u + 1) v)` that lie in the actual support category
`Alg({I})`:

```text
r_I ∘ D̃_G  ≅  Ad(n) ∘ D̃_{L_{I'}} ∘ r_{I'}.
```

Here `D̃_G` is `StandardComplex.sharpFunctor`, the terminal-cokernel functor of
the actual normalized complex of `G`; `r_I` and `r_{I'}` are the actual
normalized Jacquet functors `jacquetFunctor`; `D̃_{L_{I'}}` is
`LeviComplex.sharpFunctor … I' … Finset.univ`, the full-support terminal
functor of the actual Levi `L_{I'}`; and `Ad(n)` is `conjugationFunctor n`,
with the membership equivalence `x ∈ L_I ↔ n⁻¹ x n ∈ L_{I'}` derived inside the
statement from the associated-Levi conjugation. The objects are arbitrary
smooth members of `Alg({I})`: no finite-length, admissibility,
finite-generation, irreducibility, decomposition, vanishing or support premise
is added.

## Proof

The proof is a single term:

```lean
canonicalRationalAssociatedLeviComparisonReduction.{u, v}
  rationalCorrectedGradedVanishing.{u, v}
```

- `canonicalRationalAssociatedLeviComparisonReduction` (module
  `CanonicalRationalAssociatedLeviComparisonReductionProof`) proves
  `CanonicalRationalAssociatedLeviComparisonReductionStatement.{u, v}`, that
  is, `RationalCorrectedGradedVanishingStatement.{u, v} →
  CanonicalRationalAssociatedLeviComparisonStatement.{u, v}`. The statement is
  in the module `CanonicalRationalComplexReductionStatements`.
  [Reduction](CanonicalRationalAssociatedLeviComparisonReductionProof.md)
- `rationalCorrectedGradedVanishing` (module
  `RationalCorrectedGradedVanishingProof`) proves
  `RationalCorrectedGradedVanishingStatement.{u, v}` (module
  `RationalCorrectedFiltrationTargets`) without hypotheses: on the actual
  standard families, for `E` in `Alg({I})`, a change of the actual support
  filtration of `r_I(E_J)` at the `n`-th length-ordered Weyl element `w`
  forces, for every normalizer lift `m` of `w⁻¹`, a standard `K ⊆ J` with
  `x ∈ L_I ↔ m⁻¹ x m ∈ L_K` for all `x`.
  [Graded vanishing](RationalCorrectedGradedVanishingProof.md)

Both universe arguments are passed explicitly and agree: the reduction's
hypothesis is the vanishing statement at the same `u` and `v`, so no universe
is lowered or raised.

## Declaration-level dependencies

Modules named without a directory are in
`Langlands/Representation/Aubert/General/`.

### The reduction

`canonicalRationalAssociatedLeviComparisonReduction` uses its hypothesis
`hvan` as follows.

1. `rationalAssociatedLeviComparisonStatement_of_published`
   (`RationalAssociatedLeviReduction`) proves
   `RationalAssociatedLeviComparisonStatement.{u, v}` (`RationalTerminalJacquet`)
   from seven propositions. Six are supplied by published theorems without
   hypotheses:
   - `Langlands.GroupScheme.rationalBruhat` (module
     `Langlands.GroupScheme.Rational.RationalBruhatProof`), the rational Bruhat
     decomposition (Borel–Tits 5.15), used for the Bruhat cover
     `isBruhatCover_standard`;
     [Bruhat](../../../GroupScheme/Rational/RationalBruhatProof.md)
   - `Langlands.BruhatTits.dynamicParabolicQuotientCompact` (module
     `Langlands.BruhatTits.Parabolic.QuotientCompactProof`), compactness of
     the quotients `P_J \ G`;
     [Compactness](../../../BruhatTits/Parabolic/QuotientCompactProof.md)
   - `rationalCorrectedSurvivingSupport`
     (`RationalCorrectedSurvivingSupportProof`), the openness, invariance and
     single-orbit difference of consecutive corrected supports at a grade where
     `w` is minimal in its double coset;
     [Surviving support](RationalCorrectedSurvivingSupportProof.md)
   - `rationalCorrectedOrbitRadicalIntersectionStatement`
     (`RationalCorrectedOrbitRadicalProof`), the radical-intersection
     identities `(S1)` and `(S2)` on a surviving orbit;
     [Radical intersections](RationalCorrectedOrbitRadicalProof.md)
   - `rationalCorrectedOrbitSquaredModulus`
     (`RationalCorrectedOrbitModulusProof`), the squared modulus identity
     `δ_{U_I}(l) · δ_{U_K}(m⁻¹ l m) = δ_Z(l)²`;
     [Squared modulus](RationalCorrectedOrbitModulusProof.md)
   - `rationalCorrectedGradedTransitionStatement`
     (`RationalCorrectedGradedTransitionProof`), the actual surviving graded
     transitions of the corrected filtration.
     [Graded transitions](RationalCorrectedGradedTransitionProof.md)

   The seventh is `hvan`. Inside, `rationalAssociatedGradedExactnessStatement_of_targets`
   turns `hvan` and the graded transitions into surjectivity, injectivity and
   exactness of the associated graded differentials above the grade of
   `(longestRep I)⁻¹`, and
   `TerminalJacquet.associatedLeviComparisonStatement_of_inputs` (module
   `AssociatedLeviLongestRep`) assembles display (∗∗) along the corrected
   support filtration at that grade.
   [Rational reduction](RationalAssociatedLeviReduction.md)
   [Assembly](AssociatedLeviLongestRep.md)
2. The rational target is instantiated at the canonical data: the published
   `GroupScheme` theorems `standardCocharacter`, `standardParabolicOrder`,
   `standardParabolicEndpoints`, `standardLeviIntersection`, the root system
   `relativeRootSystem k G hG T i hi`, the canonical comparisons and
   closedness proofs of `CanonicalRationalStructure` and
   `CanonicalRationalOperator`,
   `standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement`
   (`RationalUnipotentRegularity`), and the canonical Coxeter matrix and system
   `canonicalCoxeterMatrix`, `canonicalCoxeterSystem` with the six
   relative-Weyl facts `canonicalRootLengthComparison`,
   `canonicalPositiveSimpleReflectionComparison`,
   `canonicalLeviWeylIdentification`, `canonicalMinimalityLengthCriterion`,
   `canonicalAssociatedSubsetLaws` and `canonicalAssociatedLeviConjugation`
   (`CanonicalRationalStructure`).

### The vanishing input

`rationalCorrectedGradedVanishing` is
`rationalCorrectedGradedVanishingStatement_of_jacquetVanishing`
(`RationalCorrectedGradedVanishingReduction`) applied to
`rationalSupportCategoryJacquetVanishing`
(`RationalSupportCategoryJacquetVanishingProof`), Renard, Propositions VI.5.3 (i)
and VI.7.3, on the actual families: if no standard `J' ⊆ K` is associated to
`I`, the actual normalized Jacquet module along `K` of every smooth member of
`Alg({I})` is a subsingleton. That theorem in turn rests on the association of
cuspidal supports `rationalCuspidalSupportAssociation` and on first
adjointness `Langlands.Aubert.General.FirstAdjointness.equiv`. The Markdown of
`rationalCorrectedGradedVanishing` records its transitive dependencies,
including its uses of the geometric lemma, adjointness, classification results
and character independence.

### Transitive dependencies

The following was computed in the Lean environment of the Library at commit
`eab853d077ce9b9ee1b398332f8ddb9f461f2e47`, with this module, by collecting the
constants reachable from a declaration by repeatedly following the constants
that occur in types and values (including proofs of theorems, constructors of
inductive types and recursor rules).

- From `canonicalRationalAssociatedLeviComparison`: 230,513 constants. From
  `rationalCorrectedGradedVanishing`: 229,186. From
  `canonicalRationalAssociatedLeviComparisonReduction` alone: 137,431.
- `rationalSupportCategoryJacquetVanishing`, `rationalCuspidalSupportAssociation`,
  `FirstAdjointness.equiv` and `Langlands.Geometric.closedSubgroupMackeyFiltration`
  are reachable from the theorem but not from the reduction; they enter only
  through the vanishing input. `Langlands.GroupScheme.rationalBruhat`,
  `Langlands.BruhatTits.dynamicParabolicQuotientCompact` and
  `Langlands.Geometric.closedOrbitSectionExtension` are reachable from both.
- 1,327 constants are reachable from the theorem but not from
  `rationalCorrectedGradedVanishing`; these are the constants that the
  reduction route adds. None of them has a name containing
  `Classification`, `classification`, `LanglandsQuotient`, `Tempered`,
  `tempered`, `Zelevinsky`, `SecondAdjoint`, `secondAdjoint`, `Mackey`,
  `GeometricFiltration`, `geometricTerm`, `GeometricTerm`, `GeometricLemma`,
  `FiniteLength`, `finiteLength`, `Admissible` or `admissible`. Every
  constant of the namespace `Langlands` with such a name that the theorem
  reaches is already reachable from `rationalCorrectedGradedVanishing`.
- The added constants lie in the following modules:
  - of `Langlands.Representation.Aubert.General`: `AssociatedCokernelTransport`,
    `AssociatedLeviDescent`, `AssociatedLeviLongestRep`,
    `AssociatedLeviSupport`, `AssociatedLeviSurvivingStep`,
    `CanonicalRationalAssociatedLeviComparisonProof`,
    `CanonicalRationalAssociatedLeviComparisonReductionProof`,
    `CanonicalRationalComplexReductionStatements`,
    `CanonicalRationalComplexTargets`, `CanonicalRationalOperator`,
    `CanonicalRationalStructure`, `Complex`, `CorrectedDegreeFiltration`,
    `CorrectedFiltration`, `CorrectedFiltrationNatural`,
    `CorrectedFiltrationStatements`, `CorrectedGradedContraction`,
    `CorrectedGradedExactness`, `CorrectedGradedInterface`,
    `CorrectedGradedNatural`, `CorrectedGradedReduction`,
    `CorrectedGradedTopSurjectivity`, `CorrectedOrbitJacquet`,
    `CorrectedOrbitJacquetNatural`, `EqualCentralizerHaarBalance`, `Initial`,
    `JacquetCokernelTransport`, `JacquetCutDiagram`, `LeviComplex`,
    `Naturality`, `Parabolic`, `RankOneLongestLiftNormalization`,
    `RationalAlternatingOperator`, `RationalAssociatedLeviConjugation`,
    `RationalAssociatedLeviReduction`, `RationalCorrectedFiltrationTargets`,
    `RationalCorrectedGradedReduction`, `RationalCorrectedGradedTransitionProof`,
    `RationalCorrectedOrbitBalanceModels`, `RationalCorrectedOrbitCentralizers`,
    `RationalCorrectedOrbitConditionalBalance`,
    `RationalCorrectedOrbitHaarAdapter`, `RationalCorrectedOrbitModulusProof`,
    `RationalCorrectedOrbitModulusTarget`, `RationalCorrectedOrbitRadicalProof`,
    `RationalCorrectedOrbitRadicalTarget`, `RationalCorrectedOrbitRealization`,
    `RationalCorrectedSurvivingSupportProof`, `RationalFixedLeviComparisonProof`,
    `RationalPointFamily`, `RationalRootSignTarget`,
    `RationalRootSpanCoxeterComparisons`, `RationalStandardComplex`,
    `RationalTerminalJacquet`, `RationalUnipotentRegularity`,
    `RationalWeylComparisonProof`, `RationalWeylComparisonTarget`,
    `RestrictedLeviTopology`, `StandardComplex`, `StandardFamilyStructure`,
    `Terminal`, `TerminalCokernelTransport` and `TerminalJacquet`;
  - of `Langlands.Representation.Aubert`: `ActualCutComplex`,
    `BooleanIntervalComplex`, `CutDiagramEquivalence`, `FilteredCutDiagram`,
    `FiniteProductCoinvariants`, `RankOrderedSupports`, `SignedCutComplex`,
    `SubgroupComplex`, `SubgroupComplexNaturality`, `SubgroupInitialTerm`,
    `SubgroupTransition` and `TwoSidedSupport`;
  - of `Langlands.Representation`: `Category.Abelian`, `Category.Basic`,
    `Category.NaturalCokernel`, `Filtration.Definitions`,
    `Filtration.ExactSmoothTransport`, `Filtration.FiniteFilteredCokernel`,
    `Filtration.FiniteFilteredExactness`, `Filtration.OneStep`,
    `Induction.SplitKernelValueIntegral`, `Jacquet.Localization` and
    `Jacquet.LocalizationTransition`;
  - of `Langlands.Group`: `RelativeWeylAssociatedSubsetEquiv`,
    `RelativeWeylAssociatedSubsetProof`, `RelativeWeylIndexing`,
    `RelativeWeylIndexingTargets`, `RelativeWeylLongestProof`,
    `RelativeWeylLongestSurvivorProof` and `RelativeWeylSolomonProof`;
  - of `Langlands.GroupScheme`: `Dynamic.EqualCentralizerDeterminantBalance`,
    `Rational.CocharacterCentralizerPointDetection`,
    `Rational.StandardLeviConjugationAssembly`,
    `Rational.StandardLeviConjugationProof`,
    `Rational.StandardLeviIntersectionProof`,
    `Rational.StandardLeviIntersectionReduction` and
    `Rational.StandardRelativeWeylGenerationProof`;
  - lemmas of the core modules `Init.Data.List.Basic`, `Init.Data.List.Erase`
    and `Init.Data.List.Lemmas`, and of the Mathlib modules
    `Algebra.Exact.Basic`, `Algebra.Group.Subgroup.Defs`, `Analysis.Real.Sqrt`,
    `CategoryTheory.Abelian.Subcategory`,
    `CategoryTheory.Limits.Preserves.Shapes.Kernels`,
    `CategoryTheory.Limits.Preserves.Shapes.Zero`,
    `CategoryTheory.Limits.Shapes.NormalMono.Equalizers`,
    `CategoryTheory.ObjectProperty.EpiMono`,
    `CategoryTheory.ObjectProperty.Kernels`,
    `CategoryTheory.Preadditive.AdditiveFunctor`,
    `CategoryTheory.Preadditive.Basic`, `Data.Finset.Basic`,
    `Data.Finset.Card`, `Data.Finset.Defs`, `Data.Finset.Erase`,
    `Data.Finset.Image`, `Data.Finset.Insert`, `Data.Finset.SDiff`,
    `Data.List.Basic`, `Data.Multiset.AddSub`, `Data.Set.Inclusion`,
    `GroupTheory.Coxeter.Inversion`, `LinearAlgebra.Pi` and
    `Topology.Algebra.OpenSubgroup`.

  A module in this list may also contain constants reachable from
  `rationalCorrectedGradedVanishing`; the list names the modules that contain
  at least one added constant.

Against that commit the module compiles with no errors and no warnings.

## Source

Anne-Marie Aubert, Erratum to "Dualité dans le groupe de Grothendieck de la
catégorie des représentations lisses de longueur finie d'un groupe réductif
p-adique", Trans. Amer. Math. Soc. 348 (1996), 4687–4690
(`aubert-1996-duality-erratum`, PDF SHA-256
`d76b3ef9ea2310d1a3129da990c1abd6c304027e3e939a5a1f06c666978c145f`):
the definition of `Alg({I})`, printed p. 4687, and Remarques (1) with the
definition of `D̃_G(E) = E#` and display (∗∗), printed p. 4690. The corrected
filtration argument along which the reduction assembles (∗∗) is that of the
erratum, repaired by D. Ban and C. Jantzen, "The Langlands quotient theorem for
finite central extensions of p-adic groups II: intertwining operators and
duality", Glasnik Mat. 51(71) (2016), 153–163 (`ban-jantzen-2016-duality`),
Section 4. The Jacquet vanishing input is Renard, Propositions VI.5.3 (i) and
VI.7.3. The statement modules `CanonicalRationalComplexTargets`,
`RationalTerminalJacquet` and `TerminalJacquet` give the full reading of the
target and its source locations. This module adds no new translation of a
source claim.
