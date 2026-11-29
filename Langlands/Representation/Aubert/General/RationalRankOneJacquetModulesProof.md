# The actual rational rank-one Jacquet pattern: proof

Module `Langlands.Representation.Aubert.General.RationalRankOneJacquetModulesProof`,
namespace `Langlands.Aubert.General.RationalPointFamily`.

The theorem `rationalRankOneJacquetModules` has the type
`Langlands.Aubert.General.RationalPointFamily.RationalRankOneJacquetModulesStatement.{u, v}`
of the module `Langlands.Representation.Aubert.General.RationalCorollaryTargets`,
the whole unapplied proposition at independent universes `u` (the field) and
`v` (representation carriers live in `max (u + 1) v`). It has no theorem
parameters outside that proposition. It depends only on the axioms
`propext`, `Classical.choice` and `Quot.sound`.
[Statement](RationalCorollaryTargets.md)

## What is proved

The proposition quantifies over every nonarchimedean local field `k`,
positive characteristic included, every connected reductive group scheme `G`
over `Spec k`, every maximal split torus `i`, the canonical evaluation
topology `pointTopology` on `RationalPoint k G.X` with its locally compact,
nonarchimedean and Hausdorff premises, and every generic cocharacter `ν`. It
keeps the structural statements `StandardCocharacterStatement` and
`StandardLeviIntersectionStatement`, `HasRelativeRootSystem`, closedness of
the actual standard unipotent radicals and Levis, finiteness of the Weyl
quotient, the scheme-to-point normalizer and centralizer comparisons
`hN` and `hZ`, an actual Coxeter system on the literal labels `SimpleRoot i ν`
with `RootLengthComparison`, `PositiveSimpleReflectionComparison`,
`actualLeviWeylIdentification`, `minimalityLengthCriterion` and
`associatedSubsetLaws`. Nonsplit and non-quasi-split groups and an empty
simple-root type are in scope.

For a maximal standard `J`, an irreducible finite-length representation `σ`
of `levi i ν J` that is cuspidal inside the Levi (`IsCorollaryLeviCuspidal`)
and has reducible actual normalized induction `i_J σ`, every element `n` of
the normalizer of the torus points whose class in the Weyl quotient is the
longest representative `RelativeWeylIndexing.longestRep actual J`, and every
witness `hself` that `x ↦ n * x * n⁻¹` preserves `levi i ν J`, it asserts two
actual irreducible finite-length constituents `ρ₊` and `ρ₋` of `i_J σ` in an
actual short exact sequence, in either order (`HasTwoConstituents`), with
actual isomorphisms
`r_J ρ₊ ≅ σ` and `r_J ρ₋ ≅ (conjugationFunctor n⁻¹).obj σ`, the latter
acting by `x ↦ σ(n * x * n⁻¹)`, and with `r_K ρ₊` and `r_K ρ₋` zero for
every proper standard `K ≠ J`. Here `i_J` and `r_K` are the actual
`normalizedInductionFunctor` and `jacquetFunctor` of the standard
decompositions `isSemidirectDecomposition_of_standardCocharacterStatement`.
The conclusions are object isomorphisms and zero-object assertions, not
Grothendieck-group identities.

## Proof

The Lean term is one application:

```
rationalRankOneJacquetModules_of_extraction.{u, v}
  rationalCuspidalJacquetFactorExtraction.{u, v}
```

- `rationalRankOneJacquetModules_of_extraction` (module
  `Langlands.Representation.Aubert.General.RationalRankOneJacquetDetectionReduction`)
  proves `RationalCuspidalJacquetFactorExtractionStatement.{u, v} →
  RationalRankOneJacquetModulesStatement.{u, v}`.
  [Reduction](RationalRankOneJacquetDetectionReduction.md)
- `rationalCuspidalJacquetFactorExtraction` (module
  `Langlands.Representation.Aubert.General.RationalCuspidalJacquetFactorProof`)
  proves `RationalCuspidalJacquetFactorExtractionStatement.{u, v}` without
  hypotheses. [Extraction](RationalCuspidalJacquetFactorProof.md)

The reduction passes every binder of the target, including the lift `n` and
the witness, unchanged. Its argument, documented in
[RationalRankOneJacquetDetectionReduction](RationalRankOneJacquetDetectionReduction.md),
runs as follows.

1. `rationalMaximalCuspidalJacquetDetectionFromExtraction` turns extraction
   into maximal detection: every actual irreducible subquotient `D` of `i_J σ`
   has a nontrivial Jacquet module at some maximal standard
   `univ.erase β`. [Detection](RationalMaximalCuspidalDetectionProof.md)
2. `rationalRankOneGeometricJacquet` gives the actual short exact sequence
   `0 → Ad(n⁻¹) σ → r_J (i_J σ) → σ → 0` and `r_K (i_J σ) = 0` for every
   proper standard `K ≠ J`.
   [Geometric step](RationalRankOneGeometricJacquetProof.md)
3. Exactness of the actual Jacquet functor on subquotients
   (`jacquet_subsingleton_of_isSubquotient`) forces the detecting label to be
   the one removed from `J`. The sum of the actual lengths of the maximal
   Jacquet modules of `i_J σ` is `2`, by `repLength_eq_add_of_exact` and
   `repLength_eq_one_iff`.
4. `repLength_le_two_of_jacquetFamily` bounds the length of `i_J σ` by `2`.
   Reducibility and `exists_hasTwoConstituents_of_length_le_two` give actual
   constituents in a short exact sequence. `exists_rankOneJacquetPattern_of_exact_data`
   orders them as `(ρ₊, ρ₋)` and supplies both isomorphisms and the
   vanishings.

## Declaration-level dependencies

The facts below concern the set of constants referenced, transitively, by the
type and value of `rationalRankOneJacquetModules`. A path written
`a` → `b` → … lists constants each of which refers directly to the next; it is
one route from the theorem, not necessarily the only one. Lists said to be
complete contain every named constant of the stated kind; declarations that
Lean generates during elaboration (such as `._proof_1` or `.match_1`) are left
out.

### Representation-theoretic inputs

Every representation-theoretic ingredient beyond the target's premises is a
theorem of the Library. The proof does not use the propositions
`RationalRankOneLengthTwoStatement`, `RationalRankOneSelfAssociationStatement`
or `RationalMaximalCuspidalJacquetBudgetStatement`. It does use the auxiliary
proof `RationalRankOneSelfAssociationStatement._proof_1`, which Lean
generated while elaborating that statement. That auxiliary proof shows that
`(centralizer (torusPoints i)).subgroupOf (normalizer (torusPoints i))` is a
normal subgroup, which the Weyl quotient needs to be well formed. The target
statement and `rationalRankOneJacquetModules_of_maximalDetection` refer to it
directly. It is not the self-association proposition.

### Langlands classification

No constant with a name containing `LanglandsQuotient`,
`LanglandsClassification`, `StandardModule`, `tempered` or `Tempered` occurs.
The complete list of named constants whose names contain `classification` or
`Classification` is the following. They concern algebraic groups, algebraic
representations, Cartan matrices, double cosets of compact subgroups, or
finite Weyl-group combinatorics.

- The local rank-one classification: `GroupScheme.localRankOneClassification`,
  `GroupScheme.localRankOneClassification_of_indexStatements`,
  `GroupScheme.LocalRankOneClassificationStatement` and
  `GroupScheme.LocalRankOneClassificationStatements`, with the Kneser–Tits
  reductions `GroupScheme.localKneserTits_of_rankOneLeviFactors_of_classification`
  and `GroupScheme.localAbsolutelyAlmostSimpleRankOneKneserTits_of_classification`.
  A path is `rationalCuspidalJacquetFactorExtraction` →
  `BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence` →
  `Geometry.Building.bruhatTitsAvailability` →
  `Geometry.Building.groupAxiomsExistence` →
  `Geometry.Building.rootValuationBuildingConstruction` →
  `Geometry.Building.affineIwahoriTits` →
  `GroupScheme.localRankOneClassification`.
- The classification of absolutely almost simple groups by Cartan type and of
  finite Cartan matrices: `GroupScheme.absolutelyAlmostSimpleCartanClassification`,
  `GroupScheme.AbsolutelyAlmostSimpleCartanClassificationStatement`,
  `LinearAlgebra.finiteCartanClassification`,
  `LinearAlgebra.FiniteCartanClassificationStatement`, and the lemmas
  `FiniteCartanMatrix.classification_from_leaf`,
  `FiniteCartanMatrix.classification_from_leaf_numbering`,
  `FiniteCartanMatrix.classification_of_connected`,
  `FiniteCartanMatrix.leafExtension_A_classification`,
  `FiniteCartanMatrix.leafExtension_A_simple_classification`,
  `FiniteCartanMatrix.leafExtension_B_classification`,
  `FiniteCartanMatrix.leafExtension_C_classification` and
  `FiniteCartanMatrix.leafExtension_D_classification`. A path continues from
  `GroupScheme.localRankOneClassification` →
  `GroupScheme.localRankOneTitsIndex` →
  `GroupScheme.localRankOneTitsIndexReductionToE6D4` →
  `GroupScheme.localRankOneTitsIndexReduction` →
  `GroupScheme.localRankOneTitsIndex_or_E6_or_residual_of_componentFactor` →
  `GroupScheme.absolutelyAlmostSimpleCartanClassification` →
  `LinearAlgebra.finiteCartanClassification`.
- The highest-weight classification of algebraic representations of split
  groups: `GroupScheme.splitHighestWeightClassification`,
  `GroupScheme.SplitHighestWeightClassificationStatement` and the instance
  `GroupScheme.SplitPinning.splitHighestWeightClassificationProofInst1`. It
  enters through the Tits obstruction in the exclusion of rank-one `D4`
  indices: `GroupScheme.localRankOneTitsIndex` →
  `GroupScheme.TitsIndexData.not_hasRankOneD4InnerOrNoFixedLeafIndex` → … →
  `GroupScheme.GaloisPinningData.titsObstructionValue_transfer_of_isDominantWeight`
  → `GroupScheme.splitHighestWeightClassification`.
- The classification of commutative vector subgroups:
  `GroupScheme.RelativeRoot.commutativeVectorClassification`,
  `GroupScheme.RelativeRoot.CommutativeVectorClassificationStatement`,
  `GroupScheme.RelativeRoot.centralStableVectorSubgroupOfClassification`,
  `GroupScheme.RelativeRoot.centralStableVectorSubgroup_of_classification`
  and `GroupScheme.RelativeRoot.nonempty_centralStableVectorSubgroupData_of_classification`.
  A path is `BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence` →
  `BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence_of_availability_and_basis`
  → `BruhatTits.Iwasawa.availableIwasawa` → … →
  `GroupScheme.RelativeRoot.centralStableVectorSubgroup` →
  `GroupScheme.RelativeRoot.commutativeVectorClassification`.
- Two combinatorial facts about relative Weyl groups used in the rank-one
  geometric step, `Group.RelativeWeylIndexing.coatom_fullIntersection_classification_of_proper`
  and `Group.RelativeWeylIndexing.coatom_simpleSurvivor_classification`,
  reached through `rationalRankOneJacquetModules_of_maximalDetection` →
  `rationalRankOneGeometricJacquet` →
  `rationalRankOneGeometricJacquetOfMaximalSourceFiltration` →
  `pointRankOneMiddleSequence_of_filtration` →
  `pointRankOneSelfTerm_subsingleton_of_other_class`.
- Two propositions on Cartan double cosets of compact subgroups,
  `Plancherel.RenardCartan.HasSameCompactLeviClassification` and
  `Plancherel.RenardCartan.HasSpecialCompactValuationClassification`. Each
  says that two dominant centralizer points are related by the double-coset
  relation of a compact subgroup exactly when `z' * z⁻¹` lies in the norm
  kernel `rationalCommonNormKernel`.
  They are reached through `rationalCuspidalJacquetFactorExtraction_of_jointBasis`
  → `CuspidalSupport.rationalSpecialVertexCompactInputs_of_jointBasis`, then
  `Plancherel.RenardCartan.SpecialCompactStandardLeviCompatibility` →
  `Plancherel.RenardCartan.SameCompactLeviCartanComparison`, respectively
  `rationalPositiveCartanCover`.

Two private declarations also have such names only because their module names
contain `Classification`: one in
`Langlands.GroupScheme.IntegralModel.UnramifiedModelClassification` and one in
Mathlib's
`Mathlib.FieldTheory.IsAlgClosed.Classification`.

From the module `Langlands.Representation.Classification.SupercuspidalSupport`
exactly the subquotient lemmas `SmoothRep.isSubquotient_iff_exists`,
`SmoothRep.hom_hom_injective`, `SmoothRep.hom_hom_surjective`,
`SmoothRep.IsSubquotient.of_iso_right`, `SmoothRep.IsSubrepresentation.isSubquotient`
and `SmoothRep.IsQuotient.isSubquotient` occur, with one generated auxiliary
of the first. The [extraction page](RationalCuspidalJacquetFactorProof.md)
records the Bruhat–Tits and arithmetic classification chain in detail.

### Character independence

No constant with a name containing `CharacterIndependence` occurs, and no
constant of a `Langlands.Representation` module has a name containing
`linearIndependent`. The independence of characters that occurs is
Dedekind's: Mathlib's `linearIndependent_monoidHom`, which says that distinct
monoid homomorphisms into a field are linearly independent. A path to it is
`rationalRankOneJacquetModules_of_extraction` →
`rationalMaximalCuspidalJacquetDetectionFromExtraction` →
`rationalWeylComparison` →
`GroupScheme.normalizerPointsInfiniteField` →
`GroupScheme.IsSplitTorus.hom_ext_kpoints` →
`GroupScheme.IsSplitTorus.rationalPointsDetectFunctions` →
`GroupScheme.splitTorus.rationalPointsDetectFunctions` →
`GroupScheme.splitTorus.rationalPointsDetectFunctions_diagonalizable` →
`GroupScheme.splitTorus.eq_zero_of_evaluateUnits_eq_zero` →
`linearIndependent_monoidHom`.

The complete list of constants that refer directly to
`linearIndependent_monoidHom` has thirteen entries:

- from the Library, `Algebra.HopfPointIntegralClosure.eq_zero_of_forall_evalUnits_eq_zero`,
  `BruhatTits.RationalPoints.CentralNormKernel.eq_zero_of_sum_mul_pow_eq_zero`,
  `CyclicNorm.exists_weightedTrace_ne_zero`,
  `Geometry.Building.SplitTorusUnitDetection.eq_zero_of_evaluateUnits_eq_zero`,
  `GroupScheme.Descent.galoisFunctions_linearIndependent`,
  `GroupScheme.GaloisRingCover.tensorHom_bijective`,
  `GroupScheme.TorusDensity.exists_lev_conjFamily_ne_zero`,
  `GroupScheme.exists_stabilizer_sum_ne_zero`,
  `GroupScheme.splitTorus.eq_zero_of_evaluateUnits_eq_zero` and
  `LinearAlgebra.GaloisFixedBasis.linearIndependent_automorphisms`;
- from Mathlib, `linearIndependent_toLinearMap`,
  `linearIndependent_algHom_toLinearMap` and
  `groupCohomology.Hilbert90.aux_ne_zero`.

None of the thirteen lies in a `Langlands.Representation` module. They apply
Dedekind independence to homomorphisms from products of unit groups of a field,
to the powers `n ↦ aⁿ`, and to field automorphisms and algebra homomorphisms,
that is, to algebraic and Galois characters.

### Geometric lemma

No constant with a name containing `GeometricLemma` occurs. The geometric
lemma (Renard VI.5.1) enters through the following proved theorems:

- `rationalRankOneGeometricJacquet`, through
  `rationalMaximalSourceGeometricFiltration`, for `r_K (i_J σ)` with maximal
  `J` normalized by `n`;
  [rank-one geometric step](RationalRankOneGeometricJacquetProof.md)
- `exists_pointInducedJacquetGeometricFiltration`, inside the extraction
  theorem, for `r_J (i_I σ)` with arbitrary standard `I` and `J`.
  [Filtration](RationalInducedJacquetGeometricFiltration.md)

Both construct actual finite filtrations of actual Jacquet modules whose
grades are actually isomorphic to geometric terms.

### Adjointness

The adjointness theorem for smooth representations that occurs is Frobenius
reciprocity for normalized induction,
`Langlands.Aubert.General.FirstAdjointness.equiv`. Its only direct user is
`Langlands.Aubert.General.hom_eq_zero_of_isCuspidalFor_of_induction`, reached
through `rationalCuspidalJacquetFactorExtraction_of_jointBasis`,
`rationalCuspidalJacquetFactorExtraction_of_specialVertexInputs`,
`rationalCuspidalExtractionInputs_of_specialVertexInputs` and
`pointLeviStandardInductionCuspidalExclusion_of_specialVertexInputs`. It is
used for induction from a proper standard Levi inside `levi i ν J`.
[First adjointness](FirstAdjointness.md)

The complete list of named constants of `Langlands.Representation` modules
whose names contain `adjoint`, `Adjoint`, `reciprocity`, `Reciprocity` or
`Frobenius` is:

- the constants of `FirstAdjointness`: `equiv`, `forward`, `backward`,
  `evaluation`, `evaluation_translate`, `evaluation_covariance`,
  `descendedEvaluation`, `orbitMap` and `quotient_covariance`;
- the evaluation map `Langlands.Jacquet.CharacterReciprocity.evaluation` with
  its lemmas `evaluation_translate` and `evaluation_covariance`, from the
  module `Langlands.Representation.Jacquet.ReciprocityProof`. The definition
  `FirstAdjointness.evaluation` refers to the evaluation map. The theorem
  `Langlands.Jacquet.characterReciprocity` and the proposition
  `Langlands.Jacquet.CharacterReciprocityStatement` do not occur;
- `GroupScheme.Dynamic.centralizerAdjointAction_restrict_eq_centralizingUnipotentAction`
  and `GroupScheme.Dynamic.characterRestrict_centralizerAdjointDeterminant_eq_centralizing`,
  from `Langlands.Representation.Aubert.General.CentralizingUnipotentHaarDeterminant`,
  which identify the action of a centralizer on a unipotent group, and the
  determinant of that action in Lie coordinates, with their restrictions to a
  smaller group; they enter the computation of Haar moduli.

No constant with a name containing `SecondAdjoint` occurs. Mathlib's general
`CategoryTheory.Adjunction` API also occurs.

### Cuspidal support

The cuspidal-support theorem used is Renard VI.5.3(ii),(iii), in the
extraction form `rationalCuspidalJacquetFactorExtraction`, for every
connected reductive group over every nonarchimedean local field. The complete
list of named constants of the namespace `Langlands.CuspidalSupport` that
occur has nine entries:

- `HarishChandra.averageMap_apply_mem` and
  `HarishChandra.exists_eq_zero_of_eventually_dual`. A path is
  `pointLeviStandardInductionCuspidalExclusion_of_specialVertexInputs` →
  `rationalCompactRestrictionCuspidal` →
  `normalizedJacquet_subsingleton_of_compactCoefficients_of_oppositeIwahoriBasis`
  → `Langlands.Jacquet.relations_eq_top_of_compactCoefficients_of_iwahoriBasis`
  → `Langlands.Jacquet.mem_relations_of_compactCoefficients_of_iwahoriContraction`.
- `JacquetDetectingFamilyLengthProof.lower`, reached through
  `rationalRankOneJacquetModules_of_maximalDetection` →
  `repLength_le_two_of_jacquetFamily` → `Langlands.exactFamilyLengthBound` →
  `Langlands.ExactFamilyLength.length_bound_of_detects_subquotients`.
- `QuasicuspidalEmbedding.exists_isCoatom_subrepresentation`, which chooses a
  maximal proper subrepresentation of a cyclic representation, and
  `QuasicuspidalEmbedding.isIrreducible_of_isCoatom`, which shows that the
  quotient by it is irreducible. Both are used in
  `SmoothRep.exists_isIrreducible_isSubquotient_of_nontrivial`, reached
  through `rationalMaximalCuspidalJacquetDetectionFromExtraction` →
  `exists_irreducible_cuspidal_jacquet_subquotient`.
- `RationalSpecialVertexCompactInputsStatement`, the proposition specifying
  the special-vertex compact input to extraction, and
  `rationalSpecialVertexCompactInputs_of_jointBasis`, which proves it from the
  joint special compact basis. Both are reached through
  `rationalCuspidalJacquetFactorExtraction_of_jointBasis`.
- `openSubgroup_compactOpenCofinal`, reached through
  `pointLeviStandardInductionCuspidalExclusion_of_specialVertexInputs` →
  `Langlands.Aubert.General.not_isSubquotient_of_compactRestriction` →
  `Langlands.Aubert.General.compactRestrictionProperty_compactRestrictionSubrepresentation`.
- `isIrreducible_comp_of_surjective`, reached through
  `rationalRankOneJacquetModules_of_maximalDetection` →
  `Langlands.isIrreducible_comp_continuousMulEquiv_iff`.

The namespace also contributes two generated auxiliary proofs, of
`JacquetDetectingFamilyLengthProof.lower` and of
`RationalSpecialVertexCompactInputsStatement`.

## Scope

No premise is added to the target, and no specialization is made: the field,
group, torus, cocharacter, lift and witness are those of the target. An
empty simple-root type has no maximal standard subset, so the proposition
holds vacuously there.

## Source

Anne-Marie Aubert, *Dualité dans le groupe de Grothendieck de la catégorie
des représentations lisses de longueur finie d'un groupe réductif p-adique*,
Trans. Amer. Math. Soc. 347 (1995), proof of Corollaire 1.10(b), printed
p. 2183. The extraction step follows David Renard, *Représentations des
groupes réductifs p-adiques*, Proposition VI.5.3(ii),(iii), as documented on
the [extraction page](RationalCuspidalJacquetFactorProof.md).
