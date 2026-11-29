# Zero detection on the actual rational-point support categories: proof

Module `Langlands.Representation.Aubert.General.RationalSupportCategoryZeroDetection`,
namespace `Langlands.Aubert.General.RationalPointFamily`.

The type of `rationalSupportCategoryZeroDetection` is the entire proposition
`Langlands.Aubert.General.RationalPointFamily.RationalSupportCategoryZeroDetectionStatement.{u, v}`
of the module `Langlands.Representation.Aubert.General.RationalSupportCategoryTargets`
at independent universes `u` and `v`. The theorem has no parameters outside
the proposition. It depends on the axioms `propext`, `Classical.choice` and
`Quot.sound`.
[Statement](RationalSupportCategoryTargets.md)

## What is proved

The statement quantifies over every field `k : Type u` with `ValuativeRel`,
`TopologicalSpace` and `IsNonarchimedeanLocalField`, and every connected
reductive group scheme `G` over `Spec k`. The group is the literal
rational-point group `RationalPoint k G.X` with the canonical evaluation
topology `pointTopology`, together with the `LocallyCompactSpace`,
`NonarchimedeanGroup` and `T2Space` premises for that topology. The
statement also takes an actual maximal split torus `i` and a generic
cocharacter `ν`. Its premises are `hStandard` and `hInter` for the standard
families and their intersections, `hRoots` for the relative root system,
`hN` and `hZ` for the normalizer and centralizer comparisons, and `hU` and
`hM` for closedness of the actual standard unipotent radicals and Levis.
The labels are the literal `SimpleRoot i ν`, and the families are the actual
`parabolic i ν`, `levi i ν` and `unipotent i ν`.

Let `I` be a finite subset of `SimpleRoot i ν`, possibly empty, and let `E` be
a smooth complex representation of `RationalPoint k G.X` on a carrier in
universe `max (u + 1) v`. Suppose `E` lies in the actual support category
`Alg({I})` (`IsInSupportCategory` with the association `rootAssociation i ν hN hZ`).
Suppose also that for every finite `J` and every rational point `n` with
`rootAssociation i ν hN hZ I J n` and
`∀ x, x ∈ levi i ν J ↔ n⁻¹ * x * n ∈ levi i ν I`, the actual normalized
Jacquet module `r_J(E)` is a subsingleton. Then `E` is a subsingleton.

The scope includes positive characteristic, nonsplit and non-quasi-split
groups, empty simple-root sets and relative rank zero. The statement has no
finite-length, admissibility, finite-generation, exactness, compactness or
compact-limit premise, and the proof adds none.

## Proof

The Lean term applies the conditional reduction to the extraction theorem.

```
rationalSupportCategoryZeroDetection_of_cuspidalFactors
  rationalCuspidalJacquetFactorExtraction
```

- `rationalSupportCategoryZeroDetection_of_cuspidalFactors` (module
  `Langlands.Representation.Aubert.General.RationalSupportCategoryZeroDetectionProof`)
  proves
  `RationalCuspidalJacquetFactorExtractionStatement.{u, v} →
  RationalSupportCategoryZeroDetectionStatement.{u, v}`.
  [Reduction](RationalSupportCategoryZeroDetectionProof.md)
- `rationalCuspidalJacquetFactorExtraction` (module
  `Langlands.Representation.Aubert.General.RationalCuspidalJacquetFactorProof`)
  proves `RationalCuspidalJacquetFactorExtractionStatement.{u, v}` with no
  hypothesis. [Extraction](RationalCuspidalJacquetFactorProof.md)

The steps of the combined argument are as follows.

1. The reduction installs the instances of the target: the affine instance
   from `hG.isAffineHom`, the monomorphism instance from
   `hi.isSplitSubtorus.mono`, `pointTopology` and the finite enumeration
   `simpleRelativeRootFintype`. It applies the generic theorem
   `Langlands.Aubert.General.supportCategoryZeroDetection_of_irreducibleJacquetDetection`
   (module `SupportCategoryReductions`) at the universes `u`, `u` and
   `max (u + 1) v`.
2. That generic theorem needs every standard unipotent subgroup to be a limit
   of compact subgroups. This is proved from the displayed `hStandard`, `hG`,
   `hi` and `hν` by
   `standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement`
   (module `RationalUnipotentRegularity`).
3. Its other input is irreducible Jacquet detection on the same families.
   `rationalSupportCategoryIrreducibleJacquetDetection_of_cuspidalFactors`
   (module `RationalIrreducibleJacquetFactorDetection`) derives it from the
   extraction statement through `rationalAssociatedJacquetWitnessOfCuspidalFactors`
   and the generic `associatedJacquetWitnessOfCuspidalFactors`
   (module `IrreducibleJacquetFactorDetectionReduction`). For an irreducible
   `π` in `Alg({I})`, `exists_irreducible_cuspidal_jacquet_subquotient`
   (module `RationalCuspidalJacquetSubquotient`) supplies a standard `J` with
   `r_J(π)` nonzero and an irreducible `IsLeviCuspidal` subquotient `τ` of
   `r_J(π)`. Applying the membership of `π` in `Alg({I})` to `π` itself
   gives `K`, `n` and an irreducible cuspidal `σ` with `π` a subquotient of
   the induction of the conjugate of `σ`. The conjugate is cuspidal by
   `isLeviCuspidal_conjugation`. Extraction then gives a rational point `m`
   with the root association from `K` to `J` and the Levi comparison.
   `rootAssociation_mul` (module `RationalSupportAssociationInvariance`)
   composes the associations, so `J` is associated to `I` through `m * n`
   and `r_J(π)` is nonzero.
4. The generic zero-detection proof is by contradiction. If `E` is nonzero,
   `SmoothRep.exists_isIrreducible_isSubquotient_of_nontrivial` gives an
   irreducible subquotient `π` of `E`, with no finite-length hypothesis.
   `IsInSupportCategory.of_isSubquotient` puts `π` in `Alg({I})`. Step 3
   gives an associated `J` with `r_J(π)` nonzero. On the other hand,
   `jacquet_subsingleton_of_isSubquotient` makes `r_J(π)` zero because
   `r_J(E)` is zero. This uses exactness of the actual Jacquet functor,
   `General.jacquetFunctor_map_isShortExact`, which holds under the
   compact-limit property of step 2.
5. The extraction theorem is
   `rationalCuspidalJacquetFactorExtraction_of_jointBasis` applied to
   `Langlands.BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence`.
   Its argument is the geometric filtration of `r_J(i_I σ)` together with
   the exclusion of cuspidal subquotients of proper inductions inside a
   Levi, as described in the extraction page.

## Transitive dependencies on classification, character independence, the geometric lemma and adjointness

The dependencies below were determined from closures under the constants
occurring in types and values, together with the constructors of the
inductive types reached. The closure of `rationalSupportCategoryZeroDetection`
has 228632 constants, including Mathlib's. Its names were searched for
classification, adjointness, reciprocity, independence, character, Henselian,
isogeny, existence and geometric-lemma terms. Each fully qualified name in the dependency ledger
of the extraction page was also checked against it. For character
independence the closure was also searched by the form of the types of its
constants, in the six searches described in that subsection. A declaration
path from the theorem was traced for each result that is described
individually below. For the results that are only named in lists, membership
in the closures of the parts of the proof was computed.

The same closure was computed for the parts of the proof, to locate where
each result enters.

| Part of the proof | Root declaration | Constants |
|---|---|---|
| Steps 1 to 4 | `rationalSupportCategoryZeroDetection_of_cuspidalFactors` | 62852 |
| Extraction, joint basis as a hypothesis | `rationalCuspidalJacquetFactorExtraction_of_jointBasis` | 146977 |
| Geometric filtration | `exists_pointInducedJacquetGeometricFiltration` | 137012 |
| Exclusion inside a Levi, special-vertex inputs as a hypothesis | `pointLeviStandardInductionCuspidalExclusion_of_specialVertexInputs` | 138830 |
| Joint special-compact basis | `jointSpecialCompactBasisExistence` | 213405 |

The full closure consists of `rationalSupportCategoryZeroDetection`,
`rationalCuspidalJacquetFactorExtraction` and the closures of the first two
roots and of `jointSpecialCompactBasisExistence`, since the extraction theorem
is `rationalCuspidalJacquetFactorExtraction_of_jointBasis` applied to
`jointSpecialCompactBasisExistence`. A result
*enters only through the joint basis* when the closure of
`jointSpecialCompactBasisExistence` reaches it and neither of the first two
closures does.

Of the results below, the closure of steps 1 to 4 reaches
`SmoothRep.isSubquotient_iff_exists`, `SmoothRep.hom_hom_surjective`,
`Langlands.GroupScheme.linearIndependent_simpleRelativeRoots_of_standardCocharacter_exists`
and the general lemmas that the last two subsections on character
independence list as reached by all four parts or by steps 1 to 4. The
other Library names in it that contain the searched terms concern the adjoint
action of algebraic groups (`Langlands.GroupScheme.adjoint`,
`Langlands.GroupScheme.basePointAdjoint`) and the linear independence of
simple relative roots. Every other result below enters through
`rationalCuspidalJacquetFactorExtraction`.

### Langlands classification

No declaration of the Langlands classification of representations, and no
Bernstein decomposition, is reachable. The only reachable names containing
"Bernstein" are internal to Mathlib's Schröder–Bernstein theorem for
cardinals.

### Classification results

The smooth subquotient argument uses four lemmas from the module
`Langlands.Representation.Classification.SupercuspidalSupport`:
`SmoothRep.isSubquotient_iff_exists`, `SmoothRep.hom_hom_injective`,
`SmoothRep.hom_hom_surjective` and `SmoothRep.IsSubquotient.of_iso_right`.
These are general facts about actual smooth subquotients, not a
classification theorem. Steps 1 to 4 reach two of them.
`isSubquotient_iff_exists` is reached through
`associatedJacquetWitnessOfCuspidalFactors` in step 3. `hom_hom_surjective`
is reached through `Langlands.smoothSubquotientTransitivity`, which
`IsInSupportCategory.of_isSubquotient` uses in step 4. The extraction reaches
all four.

The other classification results concern algebraic groups, their algebraic
representations and finite Cartan matrices. Some of them are reached
without the joint basis, through the geometric filtration and the exclusion
inside a Levi. The others enter only through the joint special-compact
basis.

#### Reached without the joint basis

- `Langlands.GroupScheme.RelativeRoot.commutativeVectorClassification` is
  the conjunction of two identifications with vector groups over an
  algebraically closed field. `commutativeUnipotentVectorCharZero` covers a
  smooth affine connected commutative unipotent group in characteristic
  zero. `smoothCommutativePTorsionVector` covers, in characteristic `p`, a
  smooth affine connected commutative group with `x ^ p = 1` for every point
  `x` on every scheme test. The only direct user of the conjunction is
  `Langlands.GroupScheme.RelativeRoot.centralStableVectorSubgroup`.
  The geometric filtration reaches the conjunction through its orbit
  ordering, by the path
  `exists_pointInducedJacquetGeometricFiltration`,
  `pointInducedJacquetGeometricFiltration_of_leviWeyl`,
  `pointGeometricObjectFiltrationOfEpsilonBalance`,
  `pointMinimalOrbitOrderingIdentityLast`, the standard parabolic point
  theorem `Langlands.GroupScheme.standardParabolicPointsStatement_proof`,
  `standardParabolicPointsStatement_of_bruhat_and_rankOneFactorization`, the
  relative Tits system
  `relativeTitsSystemStatement_of_bruhat_and_rankOneFactorization`,
  `RootGeneratedCentralizerStructuralPremises.dynamicRootOrderedProduct`,
  `RelativeRoot.dynamicRootOrderedProduct_of_rayDecomposition`,
  `RelativeRoot.hasOrderedSemigroupProducts_of_unipotent`, the unipotent
  ordered products `RelativeRoot.unipotentSemigroupOrderedProduct` and
  `centralStableVectorSubgroup`. This path persists when the joint basis is
  a hypothesis. The joint basis reaches the conjunction a second time,
  through
  `jointSpecialCompactBasisExistence_of_availability_and_basis`,
  `Langlands.BruhatTits.Iwasawa.availableIwasawa`, its minimal parahoric
  products, `RelativeRoot.dynamicRootOrderedProduct` and the same unipotent
  ordered products. The exclusion inside a Levi does not reach the
  conjunction.
- The centralizer theorem `Langlands.GroupScheme.dynamicCentralizerReductive`
  is reached by the geometric filtration, through
  `characterRestrict_torusFactor_injective` and
  `Langlands.GroupScheme.leviSplitComponentStatement`. The exclusion inside a
  Levi applies it directly, to show that the standard Levi schemes are
  connected reductive. Its proof reaches the following identifications of
  algebraic groups.
  - `commutativeUnipotentVectorCharZero`, the characteristic-zero half above,
    through `maximalTorusConjugacy`, `solvableMaximalTorusConjugacy` and
    `unipotentSplitTorusDomination`.
  - `Langlands.GroupScheme.perfectFieldOneDimensionalUnipotent` identifies a
    smooth affine connected unipotent group of relative dimension one over a
    perfect field with a vector group of dimension one. It is reached through
    `centralizerBorelIntersection`, `algebraicallyClosedSplitSolvable` and
    `Unipotent.algebraicallyClosedSplit`.
  - `Langlands.GroupScheme.perfectFieldUnipotentSplit` proves that a smooth
    affine connected unipotent group over a perfect field is split
    (`RelativeRoot.IsSplitUnipotent`). It is reached through
    `centralizerBorelIntersection` and
    `RelativeRoot.splitUnipotentStableVectorSubgroup`.
  - `Langlands.GroupScheme.Diagonalizable.closedSubgroupPresentation`
    identifies every closed subgroup of a diagonalizable group `D(Λ)` over a
    field, with `Λ` finitely generated abelian, with `D(Λ')` for a finitely
    generated abelian group `Λ'`. It is reached through
    `chevalleyUnipotentEnvelope` and `triangularDiagonalSplitting`.
- The predicates
  `Langlands.Plancherel.RenardCartan.HasSpecialCompactValuationClassification`
  and `HasSameCompactLeviClassification` are not classification theorems.
  They say that two dominant elements give the same compact double coset
  exactly when they differ by the norm kernel of the centralizer. They are
  reached through `CuspidalSupport.rationalSpecialVertexCompactInputs_of_jointBasis`,
  which passes from the joint-basis statement to the special-vertex inputs,
  by way of `rationalPositiveCartanCover` and
  `SpecialCompactStandardLeviCompatibility`. This happens even when the joint
  basis is a hypothesis.

#### Reached only through the joint basis

- `Langlands.GroupScheme.localRankOneClassification` classifies affine,
  simply connected, absolutely almost-simple groups of split rank one
  over a nonarchimedean local field. It is reached through
  `Langlands.Geometry.Building.bruhatTitsAvailability`,
  `groupAxiomsExistence`, `rootValuationBuildingConstruction` and
  `affineIwahoriTits`. Its direct users are `affineIwahoriTits` and
  `Langlands.GroupScheme.localKneserTits`.
- `Langlands.GroupScheme.absolutelyAlmostSimpleCartanClassification`
  numbers the Tits index of an absolutely almost-simple group over a
  field by an irreducible finite Cartan matrix.
  `Langlands.LinearAlgebra.finiteCartanClassification` gives the
  irreducible families of finite Cartan matrices. Both are reached
  through `localRankOneTitsIndex_or_E6_or_residual_of_componentFactor`
  in the rank-one index calculation.
- `Langlands.GroupScheme.splitHighestWeightClassification` classifies
  irreducible algebraic representations of a split pinned group over a
  field by their highest weights. It is reached from the rank-one Tits
  index exclusions through the Tits obstruction lemmas of
  `GaloisPinningData`.
- The module `Langlands.GroupScheme.Reductive.SplitClassificationStatement`
  states the existence theorem for split reductive groups with a given
  reduced root datum, the central isogeny theorem and the root-datum
  criterion for semisimplicity. These statements are reached through
  `Langlands.GroupScheme.isSimplyConnectedFieldExtension`, in the norm
  kernel argument of the Renard Cartan comparison supplied by the joint
  basis. The proofs `Langlands.GroupScheme.splitReductiveExistence` and
  `Langlands.GroupScheme.splitCentralIsogenyExistence` are reachable as
  well.

The scope and the inputs of these results, including the further
algebraic-group results that their proofs use, are listed in the extraction
page. [Extraction ledger](RationalCuspidalJacquetFactorProof.md)

### Character independence

For character independence the closure was also searched by the form of the
types. Below, the *conclusion* of a constant is what remains of its type
after all leading universal quantifiers and hypotheses are removed. A
*`Langlands` name* is a name in the namespace `Langlands` or a private name
of a module `Langlands.…`. The other names belong to Mathlib, to the other
dependencies, or to Library declarations stated outside that namespace. Six
searches were run over the constants of the closure.

1. Theorems whose conclusion is `LinearIndependent` (108) or `LinearIndepOn`
   (53). All 161 are named in this section.
2. Constants whose type combines linear independence with monoid or algebra
   homomorphisms, group-like elements, additive or multiplicative characters,
   or a Library name containing "character" or "GroupLike". There are 141,
   and each was inspected.
3. Theorems whose conclusion is `iSupIndep` (23), `sSupIndep` (4),
   `Finset.SupIndep` (3) or `DirectSum.IsInternal` (31). All 61 are named.
4. Theorems whose conclusion is `Disjoint` (38) or `Pairwise` (3), kept when
   the name, the printed statement, or the name of a constant occurring in
   the statement contains one of the strings "eight", "igen", "haracter",
   "Space" and "space". All 41 are named. No theorem with conclusion
   `Set.PairwiseDisjoint` passes this filter.
5. Theorems whose conclusion is not one of the four predicates of search 3
   but contains one, for example under a conjunction, an existential
   quantifier, an equivalence or an equation. Theorems whose conclusion
   contains a proposition-valued definition whose body contains one of the
   predicates, directly or through other such definitions, are included.
   The closure has three such definitions and 36 such theorems. Seven of the
   theorems have `Langlands` names. All 36 are named.
6. Definitions with `Langlands` names whose type is
   `DirectSum.Decomposition`, `GradedAlgebra`, `GradedRing`,
   `DirectSum.GAlgebra` or `SetLike.GradedMonoid`. There are 16, all of the
   first two types, and all are named.

These searches see only the form of a statement. They do not find a result
that expresses an independence in another form, such as the injectivity of a
map or the uniqueness of a decomposition, and they do not find the
consequences of the results listed. A further 81 theorems of the closure
contain one of the predicates of search 3 only in a hypothesis. They use an
independence and are not listed.

For each result, the parts of the proof that reach it are given. These are
the roots in the table above whose closures contain it: steps 1 to 4, the
geometric filtration, the exclusion inside a Levi and the joint basis. In
the lists, *the filtration* and *the exclusion* abbreviate the second and
the third. For every constant found by searches 1, 3, 4 and 6, the closure
of the extraction with the joint basis as a hypothesis contains the constant
exactly when the closure of the filtration or that of the exclusion does.
The one exception is
`Langlands.GroupScheme.linearIndependent_simpleRelativeRoots_of_standardCocharacter_exists`.
That closure and the closure of steps 1 to 4 contain it, and the closures of
the filtration, the exclusion and the joint basis do not. So a result of
these four searches that is reached by the joint basis alone enters only
through the joint basis in the sense above.

The results found concern three notions of character: multiplicative
homomorphisms into a domain, group-like elements of a coalgebra, and
rational characters of an affine group scheme as units of its coordinate
algebra. They also include the corresponding independence of weight spaces
for distinct characters. These are the subjects of the next four
subsections. The last two subsections name the other results of the
searches. None of the results found is stated for smooth representations of
the rational-point group. One of them,
`Langlands.LieKolchin.iSupIndep_weightSpace`, concerns a linear
representation of an arbitrary monoid over a field. Its only user is in the
Lie–Kolchin theorem. The closure of steps 1 to 4 contains none of the
independence results of the next four subsections.

#### Multiplicative homomorphisms

- Mathlib's `linearIndependent_monoidHom` (Dedekind) assumes `MulOneClass G`,
  `CommRing L` and `IsDomain L`. It states that the monoid homomorphisms
  `G →* L` are linearly independent over `L` as functions `G → L`. Its 13
  direct users in the closure are field, Galois, torus and Hopf-algebra
  lemmas: `linearIndependent_toLinearMap`,
  `linearIndependent_algHom_toLinearMap`, `groupCohomology.Hilbert90.aux_ne_zero`,
  `Langlands.LinearAlgebra.GaloisFixedBasis.linearIndependent_automorphisms`,
  `Langlands.GroupScheme.Descent.galoisFunctions_linearIndependent`,
  `Langlands.GroupScheme.GaloisRingCover.tensorHom_bijective`,
  `Langlands.GroupScheme.TorusDensity.exists_lev_conjFamily_ne_zero`,
  `Langlands.GroupScheme.exists_stabilizer_sum_ne_zero`,
  `Langlands.GroupScheme.splitTorus.eq_zero_of_evaluateUnits_eq_zero`,
  `Langlands.Geometry.Building.SplitTorusUnitDetection.eq_zero_of_evaluateUnits_eq_zero`,
  `Langlands.BruhatTits.RationalPoints.CentralNormKernel.eq_zero_of_sum_mul_pow_eq_zero`,
  `Langlands.CyclicNorm.exists_weightedTrace_ne_zero` and
  `Langlands.Algebra.HopfPointIntegralClosure.eq_zero_of_forall_evalUnits_eq_zero`.
  The first, second, fifth and seventh are reached without the joint basis.
  The other nine are reached only through it.
- Two of these users restate the theorem for algebra homomorphisms.
  `linearIndependent_algHom_toLinearMap K M L` assumes `CommSemiring K`,
  `Semiring M`, `Algebra K M`, `CommRing L`, `IsDomain L` and `Algebra K L`.
  It states that the `K`-algebra homomorphisms `M →ₐ[K] L` are
  `L`-linearly independent as `K`-linear maps. `linearIndependent_toLinearMap`
  (module `Mathlib.FieldTheory.Fixed`) is the same statement for `A →ₐ[R] B`.
  The first is used by `Finite.algHom K M L` (for a commutative ring `K`, a
  `K`-algebra `M` that is free and finite as a `K`-module and a commutative
  domain `L` that is a `K`-algebra, the type `M →ₐ[K] L` is finite),
  `cardinalMk_algHom_le_rank` and
  `Langlands.Algebra.SeparableTensor.embeddingEvaluationStatement`. The
  second is used by `finrank_algHom`, which Artin's fixed-field theorem
  `FixedPoints.finrank_eq_card` uses, and, only through the joint basis, by
  `Langlands.GaloisDescent.galMatrix_isUnit` and
  `Langlands.LinearAlgebra.GaloisVectorDescent.coeff_eq_zero_of_sum_eq_zero`.

One path from each part of the proof to `linearIndependent_monoidHom`
passes through the declarations listed.

- Geometric filtration: `pointInducedJacquetGeometricFiltration_of_leviWeyl`,
  `geometricEpsilon_mul_eq_one`, `characterRestrict_torusFactor_injective`,
  `Langlands.GroupScheme.centralSplitTorusCharacter`,
  `centralSplitTorusCharacter_of_centralTorusCharacter`,
  `CocharacterDetection.exists_gm_characterRestrict_ne_zero_of_isTorus`,
  `CocharacterDatum.IsDatum.exists_of_isSeparable`, `Finite.algHom` and
  `linearIndependent_algHom_toLinearMap`.
- Standard parabolic point theorem, inside the filtration:
  `Langlands.GroupScheme.rationalBruhat`, `exists_bruhat_factorization`,
  `exists_rational_lift_of_dynamicParabolic`,
  `reductiveRationalPointDensity`,
  `TorusDensity.dense_rationalPoints_of_isSplitTorus_baseChange`,
  `TorusDensity.exists_lev_normFamily_ne_zero` and
  `TorusDensity.exists_lev_conjFamily_ne_zero`.
- Exclusion inside a Levi: `dynamicCentralizerReductive`,
  `chevalleyUnipotentEnvelope`, `unipotentTorusBorelsToAllBorels`,
  `SchemeAction.isFixed_of_invariantAffineNeighborhoods_of_kostantRosenlicht`,
  `Langlands.AlgebraicGeometry.FiniteEtale.finite_sections_of_isFinite`,
  `Finite.algHom` and `linearIndependent_algHom_toLinearMap`.
- Joint basis: `jointSpecialCompactBasisExistence_of_availability_and_basis`,
  `availableIwasawa`, `Langlands.GroupScheme.parabolicDynamic`,
  `ParabolicDynamicProof.exists_dynamicPresentation_of_isParabolicSubgroup`,
  `Finite.algHom` and `linearIndependent_algHom_toLinearMap`.

#### Group-like elements

- Mathlib's `linearIndepOn_isGroupLikeElem` assumes `CommRing R`,
  `IsDomain R`, `AddCommGroup A`, `Module R A`, `Coalgebra R A` and
  `Module.IsTorsionFree R A`. It states that the set of group-like elements of `A`
  (`ε a = 1` and `Δ a = a ⊗ a`) is linearly independent over `R`. Its indexed
  form `linearIndep_groupLikeVal`, for the family `GroupLike.val`, has the same
  hypotheses.
- The direct users of `linearIndepOn_isGroupLikeElem` in the closure are
  `linearIndep_groupLikeVal` and the following.
  - `Langlands.CoalgebraDescent.exists_finite_convolutionDualEquivPi`. Let
    `C` be a finite-dimensional coalgebra over a field `k` that is spanned by
    its group-like elements. Then there are a finite type `ι` and an
    isomorphism of `k`-algebras from the convolution algebra on `C →ₗ[k] k`
    to `ι → k`.
  - `Langlands.CoalgebraDescent.subcoalgebra_groupLike_spanning`. Over a
    field, every subcoalgebra of a coalgebra spanned by group-like elements
    is spanned by its own group-like elements.
  - `Langlands.GroupLike.baseChange_bijective`. Let `C` be a coalgebra over a
    field `k` that is spanned by its group-like elements, and let `K` be a
    field that is a `k`-algebra. Then the map `g ↦ 1 ⊗ g` from the group-like
    elements of `C` to the group-like elements of the `K`-coalgebra
    `K ⊗[k] C` is bijective.
  - `Langlands.GroupScheme.Diagonalizable.groupLike_mem_of_span_eq_top`. Over
    a field, a set of group-like elements that spans the coalgebra contains
    every group-like element.
  - `MonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one` and its additive
    form `AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one`. Over a
    commutative domain `R`, the group-like elements of `R[M]` are exactly the elements
    `single g 1`.
  - `Langlands.GroupLike.domainBaseChange_bijective`, reached only through the
    joint basis. It is the same statement with a commutative domain `R` that
    is a `k`-algebra in place of the field `K`.
- The direct users of `linearIndep_groupLikeVal` are
  `Langlands.MonoidAlgebra.liftGroupLikeBialgHom_injective` and
  `Langlands.GroupLike.basisOfSpan`. The first assumes `CommRing R`,
  `IsDomain R`, `Ring A`, `Bialgebra R A` and `Module.IsTorsionFree R A`. It
  states that evaluation `R[GroupLike R A] → A` on group-like elements is
  injective. The second is the basis of group-like elements of a coalgebra
  over a field that they span. The third direct user,
  `Langlands.GroupScheme.Unipotent.groupLikeBasis`, is the same basis, with
  the spanning hypothesis stated for the range of `GroupLike.val`. It is
  reached only through the joint basis.

These results enter through the torus splitting branch of
`dynamicCentralizerReductive`, which the geometric filtration reaches through
`characterRestrict_torusFactor_injective` and `leviSplitComponentStatement`,
and which the exclusion inside a Levi applies directly. The branch passes
through `Langlands.GroupScheme.torusFiniteGaloisSplitting`.

- `Langlands.CoalgebraDescent.separablyClosedGroupLikeSpanning` and
  `groupLike_spanning_descent_of_local_finiteness` lead to
  `exists_finite_convolutionDualEquivPi`, through
  `finite_groupLike_spanning_descent`. They lead to
  `subcoalgebra_groupLike_spanning` through
  `baseChange_subcoalgebra_groupLike_spanning`.
- `SplittingAssembly.finiteGaloisSplitting_of_groupLikeSpanningDescent`,
  `SplittingAssembly.isSplit_of_isSepClosed_of_prerequisites`,
  `IsTorus.isSplitTorus_of_groupLike_span` and
  `AffineCoordinates.splitIsoOfGroupLikeSpan` lead to
  `liftGroupLikeBialgHom_injective`, through
  `Langlands.MonoidAlgebra.bialgEquivOfSpanGroupLike`. They lead to
  `MonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one`, through
  `Langlands.MonoidAlgebra.monomialGroupLikeEquiv`. They lead to
  `baseChange_bijective` and `basisOfSpan`, through
  `Langlands.GroupLike.baseChangeMulEquivOfSpan`.

`Diagonalizable.closedSubgroupPresentation` uses
`groupLike_mem_of_span_eq_top` and
`AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one`. The geometric
filtration and the exclusion inside a Levi both reach it through
`triangularDiagonalKernelGeometry` and `triangularDiagonalSplitting`. The
filtration reaches `triangularDiagonalKernelGeometry` from
`characterRestrict_torusFactor_injective`, through
`centralSplitTorusCharacter`, `reductiveCentralTorusSurjectivity`,
`reductiveCentralTorusSemisimpleQuotient`,
`algClosedReductiveNormalSolvableTorus` and `solvableTorusQuotient`. The
exclusion reaches it through `dynamicCentralizerReductive`,
`chevalleyUnipotentEnvelope`, `unipotentAllBorelsEnvelope` and
`solvableUnipotentPart`. The joint basis reaches
`dynamicCentralizerReductive` again through `availableSpecialLeviCompact` and
`standardLevi_isConnectedReductive`. It also reaches
`bialgEquivOfSpanGroupLike` through
`CentralExtensionHopfSpec.isSplitTorus_of_split`.

#### Rational characters as units of the coordinate algebra

- `Langlands.GroupScheme.CharacterLattice.linearIndepOn_of_comul` assumes a
  field `k`, a `k`-module `O` and a `k`-linear map `Δ : O → O ⊗[k] O`. It
  states that a set of nonzero vectors `a` with `Δ a = a ⊗ a` is
  `k`-linearly independent. Its proof repeats the argument of
  `linearIndepOn_isGroupLikeElem` and does not apply that theorem. Its only
  user is the next result.
- `Langlands.GroupScheme.CharacterUnits.linearIndependent_unit` assumes a
  field `k` and an affine group scheme `G` over `Spec k`
  (`IsAffineHom G.X.hom`). It states that the units `unit χ` of the
  coordinate algebra `O(G)` attached to distinct rational characters `χ` are
  `k`-linearly independent. Its direct users in the closure are as follows.
  - `Langlands.GroupScheme.SplitTorusQuotientFactor.free_finite`: let `H` be
    an affine group scheme over a field `k` that is smooth and whose
    underlying space is connected. Then every subgroup `L` of the group of
    rational characters of `H` is a free `ℤ`-module of finite rank.
  - `SplitTorusQuotientFactor.coordMap_injective`: for an affine group
    scheme `H` over a field `k` and a subgroup `L` of its group of rational
    characters, the algebra map `k[L] → O(H)` sending `l` to its unit is
    injective.
  - `Langlands.GroupScheme.CoordinateWeights.exists_characterCoefficient` and
    `Langlands.GroupScheme.MatrixRepresentation.exists_characterCoefficient`:
    for every character `χ` there is a `k`-linear functional on the
    coordinate algebra with value `1` on the unit of `χ` and value `0` on the
    unit of every other character. The first is stated for the character
    lattice of an affine commutative group scheme over a field `k`, the
    second for the rational characters of an affine group scheme over `k`.
    The first is used by `CoordinateWeights.cotangentWeightSpace_iSupIndep`,
    the independence of distinct character eigenspaces of the cotangent space.
  - `Langlands.GroupScheme.rationalCharacterLattice`, reached only through the
    joint basis: the rational characters of a connected reductive group over
    a field form a free `ℤ`-module of finite rank.
- `free_finite` and `rationalCharacterLattice` pass this independence to
  `CharacterLattice.free_and_finite` as a hypothesis. It reaches
  `CharacterLattice.finite_quotient`, which uses
  `CharacterLattice.linearIndependent_out_field`, the field form of
  `linearIndependent_out_adjoin`. For `w : Multiplicative M →* L`, with `L` a
  field extension of `k`, `M` an additive commutative group and the values of
  `w` `k`-linearly independent, and for a subgroup `P` of `M`, these state the
  following. Representatives of
  distinct cosets of `P` have values that are linearly independent over the
  subalgebra, or the subfield, generated by `w(P)`. Both are derived from the
  independence hypothesis on `w`.

One path from each part of the proof to `linearIndependent_unit` passes
through the declarations listed.

- Geometric filtration: `pointInducedJacquetGeometricFiltration_of_leviWeyl`,
  `geometricEpsilon_mul_eq_one`, `characterRestrict_torusFactor_injective`,
  `centralSplitTorusCharacter`, `reductiveCentralTorusSurjectivity`,
  `reductiveCentralTorusSemisimpleQuotient`,
  `algClosedReductiveNormalSolvableTorus`, `solvableTorusQuotient`,
  `solvableTorusQuotient_of_kernel_prerequisites`,
  `IsSolvableGroupScheme.triangularTorusQuotient`,
  `IsSplitTorus.exists_fppfQuotient_factor` and
  `SplitTorusQuotientFactor.free_finite`. The standard parabolic point
  theorem inside the filtration also reaches
  `CoordinateWeights.exists_characterCoefficient`, through
  `RootGeneratedCentralizerStructuralPremises.dynamicRootOrderedProduct`,
  `RelativeRoot.dynamicRootOrderedProduct_of_rayDecomposition`,
  `RelativeRoot.semigroupRealization`, `RelativeRoot.torusActionUnipotence`,
  `TorusUnipotence.isUnipotent_of_zero_not_mem_cotangentSupport`,
  `CoordinateWeights.coordinateWeightDecomposition` and
  `cotangentWeightSpace_iSupIndep`.
- Exclusion inside a Levi: `dynamicCentralizerReductive`,
  `centralizerUnipotentBorelContainment`, `centralizerBorelIntersection`,
  `solvableProperFixedPoint`, `algebraicallyClosedSplitSolvable`,
  `solvableTorusQuotient_of_kernel_prerequisites`,
  `triangularTorusQuotient`, `exists_fppfQuotient_factor` and `free_finite`.
- Joint basis: `Langlands.Geometry.Building.bruhatTitsAvailability`,
  `groupAxiomsExistence`, `integralModelAxioms`,
  `integralModelAxiomsStatement_of_unramified_remaining`,
  `Langlands.BruhatTits.IntegralModels.unramifiedParahoricModel`,
  `unramifiedTorusNeutralFiniteGeneration`,
  `UnramifiedTorusNeutralFiniteGeneration.characterDual_finite` and
  `rationalCharacterLattice`.

#### Weight spaces of distinct characters

These results state that subspaces on which a group, a torus or an
endomorphism acts through distinct characters, exponents or eigenvalues are
independent (`iSupIndep`), pairwise disjoint (`Disjoint`) or form an
internal direct sum (`DirectSum.IsInternal`). This is the module form of the
independence of characters. The subsection names every result of this kind
found by searches 3 to 6, and the results of search 1 derived from them.
They are grouped by the way the independence is proved. The *five character
theorems* are `linearIndependent_monoidHom`, `linearIndepOn_isGroupLikeElem`,
`linearIndep_groupLikeVal`, `CharacterLattice.linearIndepOn_of_comul` and
`CharacterUnits.linearIndependent_unit` of the previous subsections.

##### Separation of two characters by one element

- `Langlands.LieKolchin.iSupIndep_weightSpace` assumes a field `k`, a
  `k`-module `V`, a monoid `A` and `ρ : A →* Module.End k V`. It states that
  the simultaneous eigenspaces `weightSpace ρ χ = ⨅ a, (ρ a).eigenspace (χ a)`,
  for the functions `χ : A → k`, are independent (`iSupIndep`). Its proof
  is an induction over finite sets of functions. It separates `χ ≠ ψ` by
  an `a` with `χ a ≠ ψ a`, using the operator `ρ a - ψ a • 1`. Its closure
  contains none of the five character theorems. Its only user is
  `Langlands.LieKolchin.exists_common_eigenvector_derivedSeries`, in the
  Lie–Kolchin theorem. The filtration, the exclusion and the joint basis
  reach it through
  `Langlands.LieKolchin.exists_common_eigenvector_of_isSolvable`, by the
  following routes.
  - Filtration: `pointMinimalOrbitOrderingIdentityLast`,
    `standardParabolicPointsStatement_proof`, `standardParabolicEndpoints`,
    `relativeRootNegation`, `connectedReductiveFieldExtensionStatement`,
    `algebraicallyClosedRadicalFieldExtensionStatement` and
    `RadicalFieldExtension.isUnipotent_of_isNilpotent_rationalMatrix`.
  - Exclusion: `dynamicCentralizerReductive`,
    `chevalleyUnipotentEnvelope`, `unipotentAllBorelsEnvelope`,
    `solvableUnipotentPart`, `lieKolchinRationalTriangularization` and
    `Langlands.LieKolchin.exists_triangularizing`.
  - Joint basis: `availableSimultaneousStandardBasis`,
    `CongruenceGL.weakChamberContraction_congruenceSubgroupAt` and
    `relativeRootNegation`, then as for the filtration.
- `Langlands.LieKolchin.disjoint_weightSpace` has the same hypotheses. It
  states that `weightSpace ρ χ` and `weightSpace ρ ψ` are disjoint for
  functions `χ ≠ ψ`. The proof takes `a` with `χ a ≠ ψ a`. A vector `w` in
  both spaces satisfies `(χ a - ψ a) • w = 0`. Its closure contains none of
  the five character theorems. Its only user is again
  `exists_common_eigenvector_derivedSeries`, so the same three parts reach
  it by the same routes.

##### Extraction of coefficients

The results of this group are proved by expanding a coaction, or a universal
translate, in a basis indexed by characters or exponents and reading off the
coefficients.

- `Langlands.LinearAlgebra.isInternal_of_finsupp` assumes a module `V` over
  a semiring, a linear map `p : V → (ι →₀ V)` and submodules `W i` with
  `p v i ∈ W i`,
  `p w = Finsupp.single i w` for `w ∈ W i`, and coefficients summing to `v`.
  It states that `V` is the internal direct sum of the `W i`. It is read off
  from the definition `Langlands.LinearAlgebra.finsuppDecomposition`, the
  `DirectSum.Decomposition` built from the same data. The closures of both
  contain none of the five character theorems. The filtration, the exclusion
  and the joint basis reach both. The five direct users of
  `isInternal_of_finsupp` are `isInternal_weightSpace_of_isSplitTorus`, the
  two `AutomorphicAction` theorems and the two `PointedCoordinateWeights`
  theorems of this group. The other direct user of `finsuppDecomposition` is
  `splitTorus.exponentAdjointDecomposition`, below.
- `Langlands.GroupScheme.isInternal_weightSpace_of_isSplitTorus` assumes a
  field `k`, an affine group `G` over `k` that is locally of finite type, a
  split torus `T` over `k` and a homomorphism `i : T → G`. It states that
  the Lie algebra of `G` is the internal direct sum of the weight spaces
  `weightSpace i χ` over the characters `χ` of `T`. The proof expands the
  coaction of `T` in the monomial basis of the coordinate algebra of `T`,
  indexed by the exponents `I → ℤ`, and applies `isInternal_of_finsupp`.
  Its closure contains none of the five character theorems. It has 27 direct
  users in the closure. One path from each part passes through the
  declarations listed.
  - Filtration: `exists_rootSpanPointCoxeterSystem`,
    `pointCoxeterSystem_simplePairing_of_reflections`,
    `IsRelativeReflection.latticePairing_schemeWeylCharacterAction`,
    `IsConnectedReductive.relativeRootSpan_sup_restrictionRange_eq_top`,
    `IsSplitComponent.restriction_kernels_eq_relativeRootSpans`,
    `IsSplitComponent.range_cocharacterMapReal_eq_relativeCentralDirections`
    and `root_restrict_eq_zero_of_isCentral`.
  - Exclusion: `standardLeviStandardFamilies`,
    `relativeRoots_centralizer_factor`,
    `relativeRoot_pairing_eq_zero_of_le_dynamicCentralizer` and
    `root_restrict_eq_zero_of_isCentral`.
  - Joint basis: `jointSpecialCompactBasisExistence_of_availability_and_basis`,
    `validSpecialCompactRenardCartanComparison`,
    `dominantLattice_standardLevi`, `finite_positiveRelativeRoots`,
    `finite_relativeRoots` and `IsSplitTorus.finite_weightSupport`.
- Five results of the searches are derived from
  `isInternal_weightSpace_of_isSplitTorus`. The first four have its
  hypotheses. The hypotheses of the fifth are stated with it.
  - `Langlands.GroupScheme.weightSpace_disjoint` states that the weight
    spaces of two characters `χ ≠ χ'` are disjoint. All three parts reach
    it. Its five direct users are
    `RelativeRoot.subgroup_not_le_torusCentralizer`, `dynamicCentralizerRoots`,
    `isRegularCocharacter_of_centralizer_isRepresentedBy_torus`,
    `root_restrict_ne_zero_of_sameField_torusCentralizer` and
    `roots_subset_comp_of_central_kernel`. The filtration reaches the last
    through `geometricEpsilon_mul_eq_one`,
    `characterRestrict_torusFactor_injective`, `centralSplitTorusCharacter`,
    `reductiveCentralTorusSurjectivity`, `semisimplePerfect`,
    `reductiveFiniteTorusGeneration`, `noTorusUnipotent`,
    `semisimpleIsogenyReduction`,
    `SemisimpleReductionTarget.roots_eq_empty_of_geometric_semisimple_central`,
    `IsSplitTorus.roots_eq_empty_of_centralIsogeny_descent`,
    `IsCentralIsogeny.exists_divided_root` and
    `roots_comp_eq_of_centralIsogeny`.
  - `Langlands.GroupScheme.weightSpace_disjoint_iSup` states that, for a
    predicate `p` on characters and a character `χ` with `¬ p χ`, the weight
    space of `χ` is disjoint from the supremum of the weight spaces of the
    characters satisfying `p`. All three parts reach it. Its three direct
    users are `latticePairing_nonneg_of_weight_mem_parabolic`,
    `pos_of_iSup_nonneg_weightSpace_le` and `weightSpace_inf_weightRegion`.
    The filtration reaches the last through `geometricEpsilon_mul_eq_one`,
    `centralizingHaarCharacter_correctionProduct_eq_one_of_characterRestrict_injective`,
    `centralizingHaarCharacter_positiveHalf_product_of_characterRestrict_injective`,
    `centralizingHaarCharacter_product_square_of_characterRestrict_injective`,
    `Dynamic.rationalCharacterEval_centralizingDeterminant_product_square_of_characterRestrict_injective`,
    `Dynamic.centralizingDeterminant_balance_of_characterRestrict_injective`,
    `Dynamic.characterRestrict_centralizingDeterminant_balance`,
    `Dynamic.centralizingUnipotentAction_characterRestrict_determinant` and
    `weightSpace_inf_tangentSubmodule_unipotent`.
  - `Langlands.GroupScheme.RelativeRoot.disjoint_weightSpace_two_nsmul`
    states that the weight spaces of `a` and `2 • a` are disjoint for
    `a ≠ 0`. Only the joint basis reaches it. Its only direct user is
    `RelativeRoot.DoubleRootCommutatorPairing.rootQuotientLieMap_injective`,
    reached through `bruhatTitsAvailability`, `groupAxiomsExistence`,
    `rootValuationBuildingConstruction`, `valuationApartmentAxiomsExistence`,
    `valuationBuildingApartmentAxioms`,
    `valuationBuildingApartmentAxioms_of_facetFixing`,
    `ValuationBuildingData.satisfiesApartmentAxioms_of_facetFixing`,
    `valuationBuildingQuasiSplitAdjointTranslation`,
    `quasiSplitAdjointSimpleRootTransitivity`, `exists_simpleRoot_conj`,
    `exists_rootOrbitCharacterValue_conj_eq_mul`, `quotientFieldEquiv`,
    `DoubleRootCommutatorPairing.rootQuotientPointLieEquiv` and
    `DoubleRootCommutatorPairing.rootQuotientLieEquiv`.
  - The private theorem `Langlands.GroupScheme.weightSpace_baseChange_isInternal`
    of the module `Langlands.GroupScheme.Torus.WeightBaseChangeComparison`
    is the decomposition for the base change of `T`, `G` and `i` to an
    extension field `K` of `k`. Only the joint basis reaches it. Its only
    direct user is `weightSpace_baseChange_eq_iSup`, reached through
    `bruhatTitsAvailability`, `groupAxiomsExistence`,
    `rootValuationBuildingConstruction`, `affineIwahoriTits`,
    `localRankOneClassification`, `innerTypeANormOne`,
    `InnerTypeANormOneReduction.innerTypeANormOne_of_inputs`,
    `SplitPinning.baseChange`, `RootPinning.baseChangeTrivialization`
    and an auxiliary proof inside it,
    `RootPinning.weightSpace_baseChange_eq_span` and
    `weightSpace_baseChange_eq_extendedWeightSpace`.
  - `Langlands.GroupScheme.rootOrbitSumEquiv._proof_8` assumes an extension
    field `L` of `k`, a commutative group `T` over `k` whose base change to
    `L` is a split torus, an affine group `G` over `k` that is locally of
    finite type and a homomorphism `j : T → G`. It does not assume that `T`
    is split over `k` or that `L` is finite over `k`. It states that the
    Lie algebra of the base change of `G` to `L` is the internal direct sum
    of the weight spaces of the base change of `j`. It is used inside the
    definition `rootOrbitSumEquiv`,
    which sums the weight spaces of one Galois orbit of roots. Only the
    joint basis reaches it, through `bruhatTitsAvailability`,
    `groupAxiomsExistence`, `integralModelAxioms`,
    `integralModelAxiomsStatement_of_unramified_remaining`,
    `unramifiedModelKernel`, `unramifiedRootDepthKernel`,
    `unramifiedRootDepthKernel_of_multipliableCoordinates`,
    `unramifiedNoHigherRootDepthKernel`,
    `specialFibreKernel_properties_of_rootOrbit`,
    `rootFieldCoordinatesOfOrbit`, `rootOrbitFieldWeightSpaceLinearEquiv`,
    `rootOrbitFieldWeightSpaceEquiv_smul`, `rootOrbitFieldFixedSpanEquiv`
    and `rootOrbitInvariantSumEquiv`.
- `Langlands.GroupScheme.AutomorphicAction.isInternal_lieWeightSpace_of_isSplitTorus`
  assumes a field `k`, an affine group `G` over `k` with
  `LocallyOfFiniteType G.X.hom`, a group `H` over `k` with an action
  `b : AutomorphicAction H G` by automorphisms, a split torus `T` over `k`
  and a homomorphism `j : T → H`. It states that the Lie algebra of `G` is
  the internal direct sum of the weight spaces `b.lieWeightSpace j χ` of the
  action of `T` restricted along `j`. The proof is the same coefficient
  extraction, concluded by `isInternal_of_finsupp`. Its closure contains
  none of the five character theorems. Its three direct users are
  `CoordinateWeights.cotangentSupport_eq_actionWeightSupport_of_iSup_eq_top`,
  `RadicalFreeRootCentralizerData.hasTrivialUnipotentRadical` and
  `RelativeRoot.isInternal_actionWeightSpace`. One path from each part
  passes through the declarations listed.
  - Filtration: `pointInducedJacquetGeometricFiltration_of_leviWeyl`,
    `pointGeometricObjectFiltrationOfEpsilonBalance`,
    `pointMinimalOrbitOrderingIdentityLast`,
    `standardParabolicPointsStatement_proof`, `rootRankOneFactorization`,
    `RelativeRoot.kernelCentralizerComponentReductive`,
    `RelativeRoot.isConnectedReductive_kernelCentralizer_identityComponent_isAlgClosed`,
    `isConnectedReductive_of_contained_rootCentralizers`,
    `RadicalFreeRootCentralizerData.isConnectedReductive` and
    `RadicalFreeRootCentralizerData.hasTrivialUnipotentRadical`.
  - Exclusion: `relativeRootSystem`, `rootRankOneFactorization`, then as
    for the filtration.
  - Joint basis: `jointSpecialCompactBasisExistence_of_availability_and_basis`,
    `availableSpecialLeviCompact`, `standardLevi_isConnectedReductive`,
    `standardCocharacter`, `rootRankOneFactorization`, then as for the
    filtration.
- Five results of the searches are derived from the preceding theorem. They
  assume a field `k`, an affine group `G` over `k` that is locally of finite
  type, and a split torus `S` over `k`.
  - `Langlands.GroupScheme.RelativeRoot.isInternal_actionWeightSpace` is the
    case `H = S` and `j` the identity, for an action
    `b : AutomorphicAction S.toGrp G`. It states that the Lie algebra of `G`
    is the internal direct sum of the spaces `actionWeightSpace b χ`.
    `Langlands.GroupScheme.RelativeRoot.iSupIndep_actionWeightSpace` is the
    independence part of this decomposition. All three parts reach both.
    The four direct users of the first are
    `RelativeRoot.finrank_signed_semigroupWeightSpans`,
    `iSupIndep_actionWeightSpace`, `RelativeRoot.iSup_actionWeightSpace_eq_top`
    and the private theorem named below. The six direct users of
    the second are `RelativeRoot.actionWeightSpace_eq_bot_of_act_eq`,
    `RelativeRoot.actionWeightSpace_restrict_eq_iSup`,
    `RelativeRoot.map_actionWeightSpace_eq_of_surjective`,
    `TorusUnipotence.finrank_actionWeightSpace` and the two disjointness
    theorems of the next item.
  - `Langlands.GroupScheme.RelativeRoot.disjoint_actionWeightSpace_semigroupWeightSpan`
    states that, for an additive subsemigroup `A` of the character lattice
    and a character `χ ∉ A`, the space `actionWeightSpace b χ` is disjoint
    from the span of the weight spaces of the characters in `A`. All three
    parts reach it. Its four direct users are
    `RelativeRoot.HasLieImage.mem_actionWeightSupport_iff`,
    `RelativeRoot.actionWeightSupport_comap_semigroup_subset`,
    `RelativeRoot.actionWeightSupport_subset_of_tangentSubmodule_le` and
    `RelativeRoot.semigroupWeightSpan_le_iff_on_weightSupport`. The
    filtration reaches the last through
    `pointInducedJacquetGeometricFiltration_of_leviWeyl`,
    `pointGeometricObjectFiltrationOfEpsilonBalance`,
    `pointMinimalOrbitOrderingIdentityLast`,
    `standardParabolicPointsStatement_proof`,
    `standardParabolicPointsStatement_of_bruhat_and_rankOneFactorization`,
    `standardParabolicOrder_of_relativeRootSystem`,
    `relativeRootSignInclusions`, `relativeRootSignInclusions_of_connectedness`
    and `RelativeRoot.parabolic_le_iff_nonnegative_rootSupport`.
    `Langlands.GroupScheme.RelativeRoot.disjoint_weightSpace_positiveWeightSpan`
    states, for a homomorphism `i : S → G` and characters `a` and `χ` with
    `χ ≠ n • a` for every `n > 0`, that the weight space of `χ` is disjoint
    from the span of the weight spaces of the positive multiples of `a`.
    Only the joint basis reaches it. Its only direct user is
    `RelativeRoot.notMem_actionWeightSupport_subgroup_of_hasLieImage`,
    reached through `bruhatTitsAvailability`, `groupAxiomsExistence`,
    `rootValuationBuildingConstruction`, `valuationApartmentAxiomsExistence`,
    `valuationBuildingApartmentAxioms`,
    `valuationBuildingApartmentAxioms_of_facetFixing`,
    `ValuationBuildingData.satisfiesApartmentAxioms_of_facetFixing`,
    `ValuationBuildingData.derivativeRoots_affineRoots_of_isTopologyCompatible`,
    `RelativeRoot.exists_mem_rootGroupPoints_not_mem_two_smul`,
    `RelativeRoot.rootSubgroupRealization`,
    `RelativeRoot.subgroupAction_zero_weightSpace_eq_bot_of_hasLieImage` and
    `RelativeRoot.subgroupAction_weightSpace_eq_bot_of_hasLieImage`.
  - The private theorem
    `Langlands.GroupScheme.RelativeRoot.actionWeightSpace_baseChange_isInternal`
    of the module `Langlands.GroupScheme.Rational.ActionWeightBaseChange` is
    `isInternal_actionWeightSpace` for the base change of `S`, `G` and the
    action to an extension field `K` of `k`. The filtration and the joint
    basis reach it, and the exclusion does not. Its only direct user is
    `RelativeRoot.actionWeightSpace_baseChange_eq_iSup`. The filtration
    reaches that through the ordered-product path of
    `commutativeVectorClassification` above, as far as
    `RelativeRoot.hasOrderedSemigroupProducts_of_unipotent`, and then
    `RelativeRoot.HasOrderedSemigroupProducts.of_fieldExtension`,
    `isRepresentedBy_semigroupSubgroup_baseChange`,
    `semigroupSubgroup_baseChange`,
    `extendedLieSubmodule_semigroupWeightSpan` and
    `actionWeightSpace_baseChange_eq_extendedActionWeightSpace`.
- `Langlands.GroupScheme.AutomorphicAction.isInternal_lieWeightSpace_of_finiteCoordinates`
  has the same statement under a different hypothesis on `G`. It assumes a
  field `k`, an affine group `G` over `k` and
  `cG : Lie.FiniteCoordinates G d`. This is a family of linear equivalences
  between the Lie kernel of `G` over each test algebra `A` and `Fin d → A`,
  natural in `A`. It does not assume that `G` is locally of finite type. The
  other data are a group `H` over `k`, an action `b : AutomorphicAction H G`,
  a split torus `T` and `j : T → H`. The proof is the same coefficient
  extraction, concluded by `isInternal_of_finsupp`. Its closure contains
  none of the five character theorems. All three parts reach it. Its six
  direct users are
  `AutomorphicAction.finite_lieWeightSupport_of_finiteCoordinates`,
  `AutomorphicAction.lieWeightBasis._proof_11`,
  `AutomorphicAction.lieWeightBasis_mem`,
  `Lie.FiniteCoordinates.homogeneousBasis`, its auxiliary
  `Lie.FiniteCoordinates.homogeneousBasis._proof_19` and
  `RelativeRoot.HomogeneousVectorCoordinates.independent_weightSpaces`. One
  path from each part passes through the declarations listed.
  - Filtration: `pointInducedJacquetGeometricFiltration_of_leviWeyl`,
    `geometricEpsilon_mul_eq_one`,
    `centralizingHaarCharacter_correctionProduct_eq_one_of_characterRestrict_injective`,
    `centralizingHaarCharacter_positiveHalf_product_of_characterRestrict_injective`,
    `centralizingHaarCharacter_product_square_of_characterRestrict_injective`,
    `Dynamic.rationalCharacterEval_centralizingDeterminant_product_square_of_characterRestrict_injective`,
    `Dynamic.centralizingDeterminant_balance_of_characterRestrict_injective`,
    `Dynamic.characterRestrict_centralizingDeterminant_balance`,
    `Dynamic.centralizingUnipotentAction_characterRestrict_determinant`,
    `characterRestrict_determinant_of_tangentRegion`,
    `AutomorphicAction.determinantCharacter_restrict_eq_rootSum` and
    `AutomorphicAction.finite_lieWeightSupport_of_finiteCoordinates`. This
    is the determinant computation for the modulus characters of the
    geometric lemma.
  - Exclusion: `dynamicCentralizerReductive`,
    `centralizerUnipotentBorelContainment`, `centralizerBorelIntersection`,
    `IsBorelSubgroup.centralizer_product_isClosed`,
    `IsBorelSubgroup.centralizerProductClosurePointLift_comp`,
    `IsBorelSubgroup.centralizerProduct_hasRationalClosurePointLifts`,
    `RelativeRoot.splitUnipotentStableVectorSubgroup`,
    `RelativeRoot.splitUnipotentStableVectorSubgroup_of_perfectFieldUnipotentSplit`,
    `RationalDensity.splitUnipotentStableVectorSubgroup_of_isVectorGroup`,
    `RelativeRoot.IsVectorGroupOfDimension.isUnipotent`,
    `VectorGroup.isUnipotent`,
    `RelativeRoot.IsWeightVectorCoordinates.actionWeightSpace_zero_eq_bot`
    and `RelativeRoot.HomogeneousVectorCoordinates.independent_weightSpaces`.
  - Joint basis: `jointSpecialCompactBasisExistence_of_availability_and_basis`,
    `Iwasawa.availableIwasawa`, `Iwasawa.available_point_conclusions`,
    `Iwasawa.minimal_parahoric_products`,
    `RelativeRoot.dynamicRootOrderedProduct`,
    `RelativeRoot.dynamicRootOrderedProduct_of_rayDecomposition`,
    `RelativeRoot.hasOrderedSemigroupProducts_of_unipotent`,
    `RelativeRoot.unipotentSemigroupOrderedProduct`,
    `RelativeRoot.unipotentSemigroupOrderedProduct_of_solvableIntersection`,
    `RelativeRoot.IsLinearVectorCoordinates.semigroupOrderedProduct`,
    `RelativeRoot.IsLinearVectorCoordinates.homogeneousCoordinates` and
    `Lie.FiniteCoordinates.homogeneousBasis`.
- Three further declarations depend on the preceding theorem.
  - `Langlands.GroupScheme.AutomorphicAction.lieWeightBasis._proof_11` is
    its restriction to the nonzero weight spaces, obtained by
    `DirectSum.isInternal_ne_bot_iff`. Only the filtration reaches it,
    inside the definition `AutomorphicAction.lieWeightBasis` of a basis of
    weight vectors, through `determinantCharacter_restrict_eq_rootSum`,
    `determinantCharacter_restrict_eq_basisSum` and
    `differential_det_lieWeightBasis`.
  - `Langlands.GroupScheme.AutomorphicAction.finite_lieWeightSupport_of_finiteCoordinates`
    states that only finitely many weight spaces are nonzero. It is not a
    result of the searches. Only the filtration reaches it, by the path
    above.
  - `Langlands.GroupScheme.RelativeRoot.HomogeneousVectorCoordinates.independent_weightSpaces`
    assumes an affine group `V` over a field, an action `b` of a split
    torus `S` on `V` and homogeneous vector coordinates
    `q : HomogeneousVectorCoordinates b`. It states that the spaces
    `actionWeightSpace b χ` are independent. It applies the preceding
    theorem to the Lie coordinates given by the vector coordinates, at
    `H = S` and `j` the identity. All three parts reach it. Its two direct
    users are
    `HomogeneousVectorCoordinates.actionWeightSupport_coordinateSubgroup`
    and `IsWeightVectorCoordinates.actionWeightSpace_zero_eq_bot`.
- `Langlands.GroupScheme.PointedCoordinateWeights.isInternal_weightSpace`
  and `Langlands.GroupScheme.PointedCoordinateWeights.isInternal_augmentationWeightSpace`
  assume a field `k`, a commutative group `S` over `k` with an isomorphism
  `e` from `S` to the standard split torus on a finite index type, an
  affine scheme `V` over `k` and a pointed action `a` of `S` on
  `V`. They state that the coordinate algebra of `V`, and its augmentation
  ideal at the fixed point, are the internal direct sums of their weight
  spaces over the characters of `S`. Both apply `isInternal_of_finsupp` to
  the coefficients of the coaction. Their closures contain none of the five
  character theorems. All three parts reach both. Their only direct user is
  `PointedCoordinateWeights.pointedCoordinateDecomposition`, which
  `CoordinateWeights.coordinateWeightDecomposition` applies. Both are
  described in the next group.
- `Langlands.GroupScheme.splitTorus.isInternal_exponentWeightSpace` assumes a
  commutative ring `R`, an affine group `G` over `R` that is locally of
  finite type and a homomorphism `i` from the standard split torus with
  exponents `I → ℤ` to `G`. It states that the Lie algebra of `G` over `R`
  is the internal direct sum of the spaces `exponentWeightSpace I G i m`
  over the exponents `m`. It is read off from the definition
  `Langlands.GroupScheme.splitTorus.exponentAdjointDecomposition`, which
  applies `finsuppDecomposition` to the coefficients of the universal
  adjoint action. Only the joint basis reaches the two, through
  `bruhatTitsAvailability`, `groupAxiomsExistence`, `integralModelAxioms`,
  `integralModelAxiomsStatement_of_unramified_remaining`,
  `unramifiedUpstairsRadicalRootGeneration`,
  `unramifiedSingletonRadicalRootCentralizerGeneration`,
  `IntegralSplitTorusData.radicalRootCentralizerGeneration`,
  `coordinateRadicalRootCentralizerGeneration`,
  `RelativeRoot.exponentRootKernelGeneration`,
  `splitTorus.disjoint_positive_rays_fieldBaseChange`,
  `mem_indivisiblePositiveRoots_fieldCharacterEquiv_iff`,
  `mem_indivisibleRoots_fieldCharacterEquiv_iff`,
  `mem_roots_fieldCharacterEquiv_iff`,
  `mem_roots_fieldBaseChange_iff_of_isLocalRing`,
  `finrank_weightSpace_eq_of_isLocalRing`,
  `finrank_exponentWeightSpace_fieldBaseChange`,
  `exponentWeightBaseChangeEquiv` and `map_exponentWeightSpace_baseChange`.
- `Langlands.GroupScheme.Corepresented.isInternal_homogeneousSubmodule`
  assumes a commutative ring `R`, a corepresentable group functor with a
  torus action, an additive homomorphism `φ : ι → (I → ℤ)` that is injective
  and whose range contains every exponent that occurs. It states that the
  corepresenting algebra is the internal direct sum of its homogeneous
  submodules. The proof extracts the coefficient of each exponent in the
  coaction. Its closure contains none of the five character theorems. Its
  only direct user is the definition
  `Langlands.GroupScheme.Corepresented.gradedAlgebra`, which chooses the
  decomposition. `Langlands.GroupScheme.Corepresented.weightGradedAlgebra`
  is that definition at `φ` the identity. All three parts reach the three
  declarations. One path from each part passes through the declarations
  listed.
  - Filtration: `pointInducedJacquetGeometricFiltration_of_leviWeyl`,
    `geometricEpsilon_mul_eq_one`,
    `centralizingHaarCharacter_correctionProduct_eq_one_of_characterRestrict_injective`,
    `centralizingHaarCharacter_positiveHalf_product_of_characterRestrict_injective`,
    `centralizingHaarCharacter_product_square_of_characterRestrict_injective`,
    `smoothAffineCentralizingUnipotentHaarDeterminant`,
    `smoothAffineUnipotentHaarDeterminant`,
    `smoothAffineUnipotentVectorFiltration`,
    `exists_smoothAffineUnipotentVectorFiltration`,
    `Corepresented.exists_aeval_bijective_cyclicTail` and
    `Corepresented.gradedAlgebra`.
  - Exclusion: `relativeRootSystem`, `rootRankOneFactorization`,
    `rootRankOneFactorization_of_componentReductivity`,
    `RelativeRoot.hasRankOneFactorization_of_hasOppositeFactorPairs`,
    `IsOppositeFactorPair.nonmultipliable_consequences_of_noHigherRoots`,
    `hasFpqcInversionPoint_of_noHigherRoots_actual`,
    `isInversionPoint_of_noHigherRoots`, `cyclicWeightFiltration`,
    `cyclicWeightFiltration_of_model`,
    `weightFiltration_eq_weightSubgroupFunctor`,
    `isSmoothConnectedClosed_weightSubgroupFunctor`,
    `exists_aeval_bijective_cyclicTail` and `gradedAlgebra`.
  - Joint basis: `jointSpecialCompactBasisExistence_of_availability_and_basis`,
    `Iwasawa.availableIwasawa`, `Iwasawa.available_point_conclusions`,
    `Iwasawa.minimal_parahoric_products`,
    `SpecialCompact.WeylRepresentatives.special_parahoric_normalizer_surjective`,
    `RelativeRoot.exists_rootPoint_actual`,
    `exists_rootPoint_of_noHigherRoots`, `isVectorGroup_of_noHigherRoots`
    and `cyclicWeightFiltration`, then as for the exclusion.
- `Langlands.GroupScheme.GeneralLinear.CocharacterDiagonal.iSupIndep_weightColumns`
  and `Langlands.GroupScheme.GeneralLinear.CocharacterDiagonal.isInternal_weightColumns`
  assume a commutative ring `R` and a matrix representation `ρ` of a
  standard split torus over `R`. For each exponent `m : I → ℤ`, the weight
  columns of `m` are the span of the columns of the coefficient of `m` in
  the universal translate of `ρ` over `R[ℤ^I]`. The theorems state that
  these spans are independent and that the module `n → R` is their internal
  direct sum. The proofs compare coefficients of `m` in that translate.
  Only the joint basis reaches them, through
  `availableSimultaneousStandardBasis`,
  `CongruenceGL.available_simultaneousStandardBasisAt`,
  `simultaneousStandardBasisAt_integralPoints`,
  `hasIwahoriIntersectionDecomposition_congruenceSubgroupAt`,
  `exists_model_linearCongruence`,
  `GeneralLinear.exists_innerIso_comp_eq_diagonalCocharacter_of_isPrincipalIdealRing`,
  `CocharacterDiagonal.exists_diagonalizingMatrix_of_isPrincipalIdealRing`
  and `CocharacterDiagonal.exists_weightBasis`, which uses
  `isInternal_weightColumns`. That theorem is the only direct user of
  `iSupIndep_weightColumns`.
- `Langlands.GroupScheme.FiniteMatrixAlgebraTorusWeights.rowWeightSpace_iSupIndep`
  assumes a field `K`, a division `K`-algebra `D`, a finite `K`-basis `b` of
  the matrix algebra `Matrix n n D` and a homomorphism `i` from a standard
  split torus to the unit group scheme of that algebra defined by `b`. For
  an exponent `m : I → ℤ`, the row weight space of `m` is the left
  `D`-submodule of the rows `v : n → D` fixed by right multiplication by the
  universal weight idempotent of `m`. The theorem states that these
  submodules are independent. The proof uses that the projection of exponent
  `m` is the identity on the row weight space of `m` and zero on that of
  every other exponent. Only the joint basis reaches it, through
  `bruhatTitsAvailability`, `groupAxiomsExistence`,
  `rootValuationBuildingConstruction`, `affineIwahoriTits`,
  `localRankOneClassification`, `classicalTypeDSpinPresentation`,
  `alignedSpinCoverTitsIndex`, `Quaternionic.isometryMaximalSplitTorusWeights`,
  `isometryMaximalSplitTorusWeights_of_connectedIsometrySplitRank` and
  `FirstKindInvolution.exists_characters_of_isometryTorus_rank_eq`. Its two
  direct users are that theorem and
  `FirstKindInvolution.finrank_torusRowWeightSum`.

##### Independence derived from the units of characters

- `Langlands.GroupScheme.CoordinateWeights.cotangentWeightSpace_iSupIndep`
  assumes a field `k`, an affine group `G` over `k`, a commutative affine
  group `S` over `k` and an action `b : AutomorphicAction S.toGrp G`. It
  does not assume that `S` is a split torus. It states that the character
  eigenspaces `cotangentWeightSpace b χ` of the cotangent space of `G`, over
  the characters `χ` of `S`, are independent. The proof separates the units
  of distinct characters by the linear functionals of
  `CoordinateWeights.exists_characterCoefficient`, which rest on
  `CharacterUnits.linearIndependent_unit`. Of the five character theorems,
  its closure contains that one and `CharacterLattice.linearIndepOn_of_comul`.
  All three parts reach it. Its only direct user is
  `CoordinateWeights.coordinateWeightDecomposition`.
- The coordinate weight decomposition consists of two statement definitions
  and six theorems, all found by search 5.
  - `Langlands.GroupScheme.PointedCoordinateWeights.PointedCoordinateDecompositionStatement`
    is the proposition that, for every field `k`, split torus `S` over `k`,
    affine scheme `V` over `k` and pointed action `a` of `S` on `V`, both
    `weightSpace a` and `augmentationWeightSpace a` give internal direct
    sums. `Langlands.GroupScheme.PointedCoordinateWeights.pointedCoordinateDecomposition`
    proves it from `PointedCoordinateWeights.isInternal_weightSpace` and
    `isInternal_augmentationWeightSpace` of the previous group.
  - `Langlands.GroupScheme.CoordinateWeights.CoordinateWeightDecompositionStatement`
    is the proposition that, for every field `k`, affine group `G` over `k`,
    split torus `S` over `k` and action `b : AutomorphicAction S.toGrp G`,
    the coordinate algebra of `G`, its augmentation ideal and its cotangent
    space are the internal direct sums of `weightSpace b`,
    `augmentationWeightSpace b` and `cotangentWeightSpace b`, and the
    cotangent map sends each `augmentationWeightSpace b χ` onto
    `cotangentWeightSpace b χ`.
  - `Langlands.GroupScheme.CoordinateWeights.isInternal_and_map_eq_of_surjective`
    is a transport. Over a ring, for a surjective linear map `π`, an
    internal direct sum `W`, an independent family `W'` and
    `(W i).map π ≤ W' i`, it states that `W'` is an internal direct sum and
    `(W i).map π = W' i`.
  - `Langlands.GroupScheme.CoordinateWeights.isInternal_weightSpace_and_augmentationWeightSpace_of_pointed`,
    `Langlands.GroupScheme.CoordinateWeights.coordinateWeightDecomposition_of_pointed`
    and
    `Langlands.GroupScheme.CoordinateWeights.coordinateWeightDecompositionStatement_of_pointed`
    are conditional. Each takes the pointed statement as a hypothesis. The
    second and the third also take the independence of the cotangent weight
    spaces and the inclusion of the images of the augmentation weight spaces
    as hypotheses.
  - `Langlands.GroupScheme.CoordinateWeights.coordinateWeightDecomposition`
    proves `CoordinateWeightDecompositionStatement`. It applies the third
    conditional theorem to `pointedCoordinateDecomposition` and
    `cotangentWeightSpace_iSupIndep`. So its first two components come from
    the extraction of coefficients, and its cotangent component from
    `CharacterUnits.linearIndependent_unit`. It has 13 direct users in the
    closure, among them `ConeContraction.tendsto_conjCoord_augmentation`,
    `CoordinateWeights.coordinateSemigroupComparison`,
    `CoordinateWeights.cotangentLieSupport`,
    `CoordinateWeights.exists_finset_eigenfunction_generators`,
    `Dynamic.CocharacterWeights.mem_unipotent_iff_weights`,
    `TorusActionCoordinates.range_le_weightHom_of_support`,
    `TorusGradedHopf.exists_coordinate_grading`,
    `TorusUnipotence.coordComul_mem_iSup`,
    `TorusUnipotence.coordCounit_eq_zero`,
    `TorusUnipotence.finite_cotangentSupport`,
    `TorusUnipotence.isUnipotent_of_zero_not_mem_cotangentSupport` and
    `TorusUnipotence.mem_sq_of_not_mem_cotangentSupport`.

  All three parts reach the two definitions and the six theorems. One path
  from each part to `coordinateWeightDecomposition` passes through the
  declarations listed.
  - Filtration: `pointInducedJacquetGeometricFiltration_of_leviWeyl`,
    `pointGeometricObjectFiltrationOfEpsilonBalance`,
    `pointMinimalOrbitOrderingIdentityLast`,
    `standardParabolicPointsStatement_proof`,
    `standardParabolicPointsStatement_of_bruhat_and_rankOneFactorization`,
    `relativeTitsSystemStatement_of_bruhat_and_rankOneFactorization`,
    `RootGeneratedCentralizerStructuralPremises.dynamicRootOrderedProduct`,
    `RelativeRoot.dynamicRootOrderedProduct_of_rayDecomposition`,
    `RelativeRoot.semigroupRealization`, `RelativeRoot.torusActionUnipotence`,
    `TorusUnipotence.isUnipotent_of_actionWeightSpace_zero_eq_bot` and
    `TorusUnipotence.isUnipotent_of_zero_not_mem_cotangentSupport`.
  - Exclusion: `relativeRootSystem`, `rootRankOneFactorization`,
    `RelativeRoot.kernelCentralizerComponentReductive`,
    `RelativeRoot.isConnectedReductive_kernelCentralizer_identityComponent_isAlgClosed`,
    `isConnectedReductive_of_contained_rootCentralizers`,
    `RadicalFreeRootCentralizerData.isConnectedReductive`,
    `RadicalFreeRootCentralizerData.hasTrivialUnipotentRadical`,
    `centralizingCocharacter_spec`,
    `IsSplitTorus.exists_cocharacter_centralizer`,
    `AutomorphicAction.exists_cocharacter_fixedSubgroup` and
    `CoordinateWeights.exists_finset_eigenfunction_generators`.
  - Joint basis: `availableSimultaneousStandardBasis`,
    `CongruenceGL.available_simultaneousStandardBasisAt`,
    `CongruenceGL.simultaneousStandardBasisAt_integralPoints`,
    `simultaneousStandardBasisAt_of_cofinal_weakIwahoriNormalFamily`,
    `IsCompatibleStandardSplitComponent.contractionAndCofinality_of_weak`,
    `IsCompatibleStandardSplitComponent.uniform_containment_and_cofinality`,
    `IsCompatibleStandardSplitComponent.uniform_contraction`,
    `RepresentedParabolic.presentationConeContraction`,
    `ConeContraction.tendsto_conjPoint` and
    `ConeContraction.tendsto_conjCoord_augmentation`.
- `Langlands.GroupScheme.TorusUnipotence.weightGradedAlgebra`, found by
  search 6, is the `GradedAlgebra` structure on `CoordinateWeights.weightSpace b`
  for a split torus `S` acting on an affine group `H` over a field. Its
  decomposition is chosen from the first component of
  `coordinateWeightDecomposition`. The auxiliary theorem
  `Langlands.GroupScheme.TorusUnipotence.weightGradedAlgebra._proof_5`,
  found by search 3, is that component. Only the joint basis reaches the
  two, through `jointSpecialCompactBasisExistence_of_availability_and_basis`,
  `RenardCartan.validSpecialCompactRenardCartanComparison`,
  `availableSpecialCompactRenardComparison`,
  `ParahoricBuildingData.normal_normalizerZero`,
  `ZeroSubgroupDatum.coverImageCentralizerNormKernel`,
  `isSimplyConnectedFieldExtension`, `splitCentralIsogenyExistence`,
  `splitCommonTorusIsomorphism`, `splitRankOneCommonTorusIsomorphism`,
  `splitRankOneRootCell`, `rankOne_exists_rootCell`, `rankOne_exists_cell`,
  `rankOne_exists_rootGroup` and
  `TorusUnipotence.exists_positiveWeight_coordinates`.
- `Langlands.GroupScheme.MatrixRepresentation.characterSpace_iSupIndep`
  assumes a field `k`, an affine group `G` over `k` and a matrix
  representation `ρ : MatrixRepresentation G n` with `n` finite. It states
  that the character spaces `ρ.characterSpace χ`, over the rational
  characters `χ` of `G`, are independent. The proof applies to a vanishing
  sum the projectors `ρ.characterProjector χ`, which are built from the
  functionals of `MatrixRepresentation.exists_characterCoefficient` and so
  rest on `CharacterUnits.linearIndependent_unit`. Of the five character
  theorems, its closure contains that one and
  `CharacterLattice.linearIndepOn_of_comul`. Only the joint basis reaches
  it. Its two direct users are
  `GaloisPinningData.LeviComparison.representationWeightSpace_inf_isotypicSubspace_le`
  and the next theorem.
- Four results of the searches are derived from `characterSpace_iSupIndep`.
  They assume a split pinning `p` of an affine group `G` over a field `k`
  and a matrix representation `ρ` of `G`. Only the joint basis reaches them.
  - `Langlands.GroupScheme.SplitPinning.iSupIndep_representationWeightSpace`
    states that the weight spaces `p.representationWeightSpace ρ lam`, over
    the characters `lam` of the torus of `p`, are independent. These are the
    character spaces of the restriction of `ρ` to that torus. It has seven
    direct users in the closure, among them the next three results.
  - `Langlands.GroupScheme.SplitPinning.isInternal_pathWeightSpace` assumes
    that `ρ` has highest weight `lam`, a path component `β` of length `L`
    and that `lam` is path fundamental for `β`. It states that the space of
    `ρ` is the internal direct sum of the weight spaces of the `L + 1` path
    weights. Its three direct users are
    `SplitPinning.card_eq_of_isHighestWeight`, `SplitPinning.pathWeightBasis`
    and `SplitPinning.pathWeightBasis_mem`.
  - The private theorem `Langlands.GroupScheme.SplitPinning.disjoint_succ`
    of the module `Langlands.GroupScheme.Rational.PathReflectionScalars`
    assumes a path component `β` of length `L`, a character `lam` that is
    path fundamental for `β` and an index `i < L`. It does not assume that
    `ρ` has highest weight `lam`: `ρ` is any matrix representation of `G`.
    It states that the weight spaces
    `p.representationWeightSpace ρ (pathWeight β lam i)` and
    `p.representationWeightSpace ρ (pathWeight β lam (i + 1))` are disjoint.
    The bound `i < L` is used: the proof applies
    `RootDatumPathWeights.pathWeight_injOn`, which separates the path
    weights of indices at most `L`, and the path weights of indices `L` and
    `L + 1` are equal. Its only direct user is the private
    `SplitPinning.eq_zero_of_mem_both` of the same module.
  - `Langlands.GroupScheme.SplitPinning.linearIndependent_normalizedPathVector`,
    found by search 1, assumes that `ρ` has highest weight `lam`, a path
    component `β` of length `L`, that `lam` is path fundamental for `β`, a
    family `x : p.NormalizedSimpleRootParametrizations`, which supplies a
    normalized parametrization of the root group of each simple root, and a
    nonzero vector `v₀` of the weight space of `pathWeight β lam 0`, which
    is the weight `lam`. It states that the `L + 1` vectors
    `normalizedPathVector hρ hβ hlam x v₀ j`, for `j : Fin (L + 1)`, are
    linearly independent in `d → k`. The vector of index `j` lies in the
    weight space of `pathWeight β lam j` and is nonzero by
    `SplitPinning.normalizedPathVector_ne_zero`, which needs `v₀ ≠ 0`. The
    path weights of indices at most `L` are distinct, and the proof applies
    `iSupIndep.linearIndependent`. Its two direct users are
    `SplitPinning.normalizedPathBasis` and
    `SplitPinning.normalizedPathBasis_apply`.

  The joint basis reaches `linearIndependent_normalizedPathVector`, and
  through it `iSupIndep_representationWeightSpace` and
  `characterSpace_iSupIndep`, by `bruhatTitsAvailability`,
  `groupAxiomsExistence`, `integralModelAxioms`,
  `integralModelAxiomsStatement_of_unramified_remaining`,
  `unramifiedModelKernel`, `quasiSplitSteinbergQuotient`,
  `ClassFunctions.stronglyRegularRationalLifting`,
  `splitEvenChainCrossSection`, `EvenChainData.exists_crossConstants`,
  `SplitPinning.charpoly_rootFactorProduct`,
  `SplitPinning.charpoly_normalizedPathMatrix` and
  `SplitPinning.normalizedPathBasis`. It reaches `disjoint_succ` from
  `EvenChainData.exists_crossConstants` by
  `EvenChainData.charpoly_patternProduct`,
  `SplitPinning.pathRootScalar_adjacent_ne_zero`,
  `SplitPinning.canonicalAdjacentRootMap_normalizedPathVector`,
  `SplitPinning.canonicalReflection_normalizedPathVector_succ`,
  `SplitPinning.canonicalReflection_mulVec_of_mem_succ` and
  `SplitPinning.eq_zero_of_mem_both`.

##### Eigenspaces of one endomorphism

- Mathlib's `Module.End.disjoint_genEigenspace`,
  `Module.End.independent_genEigenspace`, `Module.End.eigenspaces_iSupIndep`
  and `Module.End.independent_maxGenEigenspace` assume a commutative ring
  `R` that is a domain (`IsDomain R`), an `R`-module `M` with
  `Module.IsTorsionFree R M` and an endomorphism `f` of `M`. The first
  states that the generalized eigenspaces `f.genEigenspace μ₁ k` and
  `f.genEigenspace μ₂ l` are disjoint for `μ₁ ≠ μ₂` and any exponents
  `k l : ℕ∞`. The second states that, for a fixed exponent `k : ℕ∞`, the
  spaces `f.genEigenspace μ k` over the scalars `μ` are independent. It is
  proved by induction over finite sets of scalars from the first. The third
  is the case `k = 1`, the ordinary eigenspaces. The fourth is the case
  `k = ⊤`, the maximal generalized eigenspaces. Their closures contain none
  of the five character theorems. All three parts reach the four theorems.
  The only direct user of the first is the second. The direct users of the
  second are the third and the fourth.
- `Langlands.Algebra.SemisimpleDerivation.eigenGrading._proof_2` is the only
  direct user of `eigenspaces_iSupIndep`. It assumes a field `k`, a
  commutative `k`-algebra `A` and a derivation `D` of `A` with
  `HasEigenDecomposition`. It states that `A` is the internal direct sum of
  the eigenspaces of `D`. It is used inside the definition
  `Langlands.Algebra.SemisimpleDerivation.eigenGrading`, found by search 6,
  the grading of `A` by the eigenvalues of `D`. All three parts reach the
  two. The filtration reaches them through
  `pointInducedJacquetGeometricFiltration_of_leviWeyl`,
  `geometricEpsilon_mul_eq_one`, `characterRestrict_torusFactor_injective`,
  `centralSplitTorusCharacter`, `reductiveCentralTorusSurjectivity`,
  `semisimplePerfect`, `reductiveFiniteTorusGeneration`, `noTorusUnipotent`,
  `Lie.semisimpleCentralizerSmooth`,
  `Lie.smooth_elementCentralizer_of_isSemisimple`,
  `Lie.smooth_elementCentralizerQuotient_of_isSemisimple`,
  `SemisimpleDerivation.smooth_quotient_imageIdeal_of_eigenBaseChange` and
  `SemisimpleDerivation.smooth_quotient_imageIdeal`. The exclusion and the
  joint basis reach the same `Lie.smooth_elementCentralizer_of_isSemisimple`,
  the exclusion from `relativeRootSystem`, `rootRankOneFactorization` and
  `RelativeRoot.kernelCentralizerComponentReductive`, and the joint basis
  from `availableSimultaneousStandardBasis`.
- `Langlands.GroupScheme.CentralSurjectionImage.EigenGrading.isInternal_eig`
  is the only direct user of `independent_maxGenEigenspace`. It assumes a
  field `k`, a commutative `k`-bialgebra `B`, an algebraically closed
  extension field `K` of `k` and an algebra homomorphism `e : B →ₐ[k] K`. It
  states that `K ⊗[k] B` is the internal direct sum of the maximal
  generalized eigenspaces of right translation by `e`. The proof adds to the
  independence that these eigenspaces span, which uses local finiteness.
  Its only direct user is the definition
  `Langlands.GroupScheme.CentralSurjectionImage.EigenGrading.decomposition`,
  found by search 6. All three parts reach the two. The filtration reaches
  them through `pointInducedJacquetGeometricFiltration_of_leviWeyl`,
  `geometricEpsilon_mul_eq_one`,
  `characterRestrict_torusFactor_injective`, `centralSplitTorusCharacter`,
  `reductiveCentralTorusSurjectivity`, `semisimplePerfect`,
  `reductiveFiniteTorusGeneration`, `noTorusUnipotent`,
  `nilpotentCentralTorus`, `IsNilpotentGroupScheme.isUnipotent_of_no_torus`,
  `AbsoluteNoCocharacter.isUnipotent_of_gm_hom_eq_zero`,
  `AbsoluteNoCocharacter.character_eq_zero_of_gm_hom_eq_zero`,
  `CentralSurjectionImage.exists_gm_characterRestrict_ne_zero_of_point`,
  `CentralSurjectionImage.exists_datum_of_point`,
  `EigenGrading.exists_grading` and `EigenGrading.conv_wt`. The exclusion
  and the joint basis reach the same `exists_datum_of_point`, the exclusion
  from `relativeRootSystem`, `rootRankOneFactorization` and
  `RelativeRoot.kernelCentralizerComponentReductive`, and the joint basis
  from `bruhatTitsAvailability`, `bruhatTitsAvailabilityReduction` and
  `buildingComparisonAxiom`.
- Mathlib's `Module.End.generalized_eigenvec_disjoint_range_ker` assumes a
  field `K`, a finite-dimensional `K`-space `V`, an endomorphism `f` and a
  scalar `μ`. With `n = finrank K V`, it states that the range of
  `(f - μ) ^ n` is disjoint from its kernel, the generalized eigenspace of
  `μ`. It concerns one eigenvalue, not two distinct ones. All three parts
  reach it. Its only direct user is `Module.End.iSup_maxGenEigenspace_eq_top`,
  which the filtration reaches from
  `Lie.smooth_elementCentralizerQuotient_of_isSemisimple` through
  `Lie.IsSemisimpleElement.hasEigenDecomposition_conjugation_baseChange`,
  `Lie.IsSemisimpleElement.geometricCoefficient_range_le_eigenspaces` and
  `Module.End.IsSemisimple.iSup_eigenspace_eq_top`.

##### Transports of a given decomposition

In these results an independence or an internal direct sum is a hypothesis,
or part of a given grading, and is carried to another family.

- `Langlands.GroupScheme.PointedCoordinateWeights.tensorWeightSpace_iSupIndep`
  assumes a field `k`, a commutative group `S` over `k`, affine schemes `V`
  and `W` over `k`, pointed actions `a` of `S` on `V` and `b` of `S` on `W`,
  and the hypothesis that
  `weightSpace (a.prod b)` gives an internal direct sum for the product
  action. The spaces `tensorWeightSpace a b χ` are the images of the weight
  spaces of the product action under the algebra isomorphism between the
  coordinate algebra of the product and the tensor product of the coordinate
  algebras. The theorem states that they are independent. The proof
  transports the independence along that isomorphism. Its closure contains
  none of the five character theorems. All three parts reach it. Its two
  direct users are `TorusUnipotence.coordComul_mem_iSup`, in the graded
  comultiplication argument, and
  `PointedCoordinateWeights.weight_mem_sum_of_identity_slices`, which only
  the joint basis reaches. One path from each part passes through the
  declarations listed.
  - Filtration: the path to `coordinateWeightDecomposition` above as far as
    `TorusUnipotence.isUnipotent_of_zero_not_mem_cotangentSupport`, then
    `TorusUnipotence.coordComul_mem_iSup`. This path persists when the joint
    basis is a hypothesis.
  - Exclusion: `relativeRootSystem`, `rootRankOneFactorization`,
    `rootRankOneFactorization_of_componentReductivity`,
    `RelativeRoot.exists_oppositeFactorPair_of_componentReductivity`,
    `RelativeRoot.exists_parabolic_mul_normalizer_mul_parabolic`,
    `RelativeRoot.normalizerRepresentativeOfFixedCoset`,
    `RelativeRoot.exists_unipotent_normalizer_adjustment_of_range_le`,
    `RelativeRoot.exists_unipotent_conjugacy_of_range_le_parabolic_descendedAction`,
    `RelativeRoot.limit_factor_character_ne_zero_of_descendedAction` and
    `RelativeRoot.torusActionUnipotence`, then as for the filtration.
  - Joint basis: `jointSpecialCompactBasisExistence_of_availability_and_basis`,
    `Iwasawa.availableIwasawa`, `Iwasawa.available_point_conclusions`,
    `Iwasawa.minimal_parahoric_products`,
    `RelativeRoot.dynamicRootOrderedProduct`,
    `RelativeRoot.dynamicRootOrderedProduct_of_rayDecomposition` and
    `RelativeRoot.semigroupRealization`, then as for the filtration.
- `Langlands.GroupScheme.TorusUnipotence.iSupIndep_regrade` and
  `Langlands.GroupScheme.TorusUnipotence.isInternal_regrade` assume a field
  `k`, a `k`-module, a family of submodules `W χ` indexed by an additive
  commutative group `X` and an additive homomorphism `w : X → ℤ`. The submodule
  `regrade W w d` is the supremum of the `W χ` with `w χ = d`. The first
  states that the regraded family is independent when `W` is. The second
  adds that it is an internal direct sum when the `W χ` also span. The
  definition `Langlands.GroupScheme.TorusUnipotence.gradedAlgebraRegrade`,
  found by search 6, assumes a commutative `k`-algebra `A` and submodules
  `W χ` of `A` that are independent and span, with `1 ∈ W 0` and
  `W χ * W ψ ≤ W (χ + ψ)`. It is the resulting `ℤ`-grading of `A`. Its
  auxiliary theorem
  `Langlands.GroupScheme.TorusUnipotence.gradedAlgebraRegrade._proof_4`,
  found by search 3, restates `isInternal_regrade`. All three parts reach
  the four declarations. The direct users of `isInternal_regrade` are that
  auxiliary theorem and
  `TorusUnipotence.isUnipotent_of_zero_not_mem_cotangentSupport`, reached by
  the three paths of the previous item. The direct users of
  `gradedAlgebraRegrade` are `TorusGradedHopf.exists_coordinate_grading` and
  `TorusUnipotence.exists_eq_smul_one_of_regrade`.
- `Langlands.Algebra.GradedHopf.regradedAlgebra`, found by search 6, assumes
  commutative rings `k` and `A`, a graded `k`-algebra structure `𝒜` on `A`
  indexed by `ι` and an additive equivalence `φ : ι' ≃+ ι`. It is the graded
  algebra structure on the reindexed family `𝒜 ∘ φ`. Its auxiliary theorem
  `Langlands.Algebra.GradedHopf.regradedAlgebra._proof_3`, found by search
  3, states that the reindexed family is an internal direct sum. Five
  further definitions found by search 6 are built on it or on the same
  pattern. `Langlands.Algebra.GradedHopf.negGradedAlgebra` is the case of
  negation on `ℤ`. `Langlands.Algebra.GradedHopf.quotGradedAlgebra` assumes
  a graded `k`-algebra structure `𝒜` on `A` indexed by an additive
  commutative monoid `ι`, an additive map `e : ι' → ι` that is injective,
  and an ideal `J` of `A` that is homogeneous for `𝒜` and contains every
  piece `𝒜 i` whose degree `i` is not in the range of `e`. It is the graded
  algebra structure on `A ⧸ J` whose piece of index `i'` is the image of
  `𝒜 (e i')`. The containment hypothesis is needed for the pieces to span
  the quotient: the proof uses it to send every piece of degree outside
  the range of `e` to zero. The other three are instances of this quotient
  construction. `Langlands.Algebra.GradedHopf.positiveGradedAlgebra`
  assumes a `ℤ`-graded `k`-algebra structure `𝒜` on `A` and an algebra map
  `ε : A →ₐ[k] k`. It takes for `J` the ideal `positiveIdeal 𝒜 ε`,
  generated by the homogeneous elements of negative degree and the
  elements of degree `0` killed by `ε`, and for `e` the inclusion of `ℕ`
  in `ℤ`. The containment holds because an integer outside the range of
  `e` is negative. `Langlands.Algebra.GradedHopf.minusGradedAlgebra` and
  `Langlands.Algebra.GradedHopf.plusGradedAlgebra` assume a `ℤ`-graded
  bialgebra `A` over `k`. They take for `e` the identity of `ℤ`, so that
  the containment hypothesis is empty, and for `J` the ideal
  `minusIdeal 𝒜`, which is the ideal `positiveIdeal` of the negated
  grading and the counit, or the ideal `plusIdeal 𝒜`, which is
  `positiveIdeal 𝒜` of the counit. The filtration and the joint basis reach these
  seven declarations, and the exclusion does not. The filtration reaches
  `regradedAlgebra` by the ordered-product path as far as
  `RelativeRoot.dynamicRootOrderedProduct_of_rayDecomposition`, then
  `RelativeRoot.semigroupRealization`,
  `RelativeRoot.torusActionSplitUnipotence`,
  `GradedHopf.isSplitUnipotent_of_graded`, `GradedHopf.exists_splitDatum`,
  `GradedHopf.exists_homogeneous_polynomial_coordinates` and
  `negGradedAlgebra`.
- `Langlands.GroupScheme.TorusGradedHopf.gradedAlgebraPull`, found by search
  6, assumes a field `k`, a commutative `k`-bialgebra `A`, a commutative
  `k`-algebra `B`, an algebra isomorphism `e : A ≃ₐ[k] B` and a
  `ℤ`-grading `ℬ` of `B`. It is the pulled-back grading of `A`. Its
  auxiliary theorems found by search 3 are
  `Langlands.GroupScheme.TorusGradedHopf.gradedAlgebraPull._proof_2`, which
  states that the given grading `ℬ` is an internal direct sum, and
  `Langlands.GroupScheme.TorusGradedHopf.gradedAlgebraPull._proof_5`, which
  states that the pulled-back family is an internal direct sum when `ℬ` is.
  The filtration and the joint basis reach the three, and the exclusion
  does not. The filtration reaches them by the same path as far as
  `RelativeRoot.torusActionSplitUnipotence`, then
  `TorusGradedHopf.exists_graded_of_noZeroWeight` and
  `TorusGradedHopf.exists_grading_of_coordinate_equiv`.

##### From independent subspaces to independent vectors

- Mathlib's `iSupIndep.linearIndependent`, found by search 1, assumes a ring
  `R` that is a domain, a torsion-free `R`-module, an independent family of
  submodules `p i` and nonzero vectors `v i ∈ p i`. It states that the
  `v i` are linearly independent. All three parts reach it. Its two direct
  users are `SplitPinning.linearIndependent_normalizedPathVector` above and
  `iSupIndep.subtype_ne_bot_le_rank`. The filtration reaches the latter
  from `Langlands.LieKolchin.exists_common_eigenvector_derivedSeries`,
  through `iSupIndep.fintypeNeBotOfFiniteDimensional` and
  `iSupIndep.subtype_ne_bot_le_finrank_aux`.

#### Other results of searches 3 to 6

The remaining results of searches 3 to 6 are named here by subject, with
the parts that reach them. Where a list is grouped by parts, a group "only
the joint basis" contains the results that the joint basis reaches and that
steps 1 to 4, the filtration and the exclusion do not reach, and similarly
for the other groups.

- Sets of characters. Twelve Library theorems found by search 4 conclude
  that subsets of a character lattice, subsets of a type with an addition,
  or subspaces of the rational vector space that a character lattice spans,
  are disjoint. They concern characters as elements of a lattice, not as
  functions on a group.
  - For a character `a`, the set `cyclicTail a 1` consists of the multiples
    `n • a` with `n ≥ 1`. Seven theorems state that `cyclicTail a 1` and
    `cyclicTail b 1` are disjoint for two distinct elements `a ≠ b` of a set
    of indivisible roots (`indivisibleRoots`, `indivisiblePositiveRoots` or
    `semigroupIndivisibleRoots`). Their hypotheses on the torus and its
    roots differ from theorem to theorem. They are
    `Langlands.GroupScheme.RelativeRoot.disjoint_cyclicTail_indivisibleRoots`,
    which the filtration and the joint basis reach, and the following,
    which only the joint basis reaches:
    `Langlands.GroupScheme.RelativeRoot.HasOppositeFactorPairs.disjoint_cyclicTail_indivisibleRoots`,
    `Langlands.GroupScheme.RelativeRoot.disjoint_cyclicTail_semigroupIndivisibleRoots`,
    `Langlands.GroupScheme.LeviGluing.disjoint_cyclicTail`,
    `Langlands.Geometry.Building.KPApartmentData.disjoint_cyclicTail_indivisibleRoots`,
    `Langlands.BruhatTits.IntegralModels.IntegralTorusData.disjoint_cyclicTail_indivisibleRoots_specialFibre`
    and
    `Langlands.BruhatTits.IntegralModels.IntegralSplitTorusData.disjoint_cyclicTail_special_indivisiblePositiveRoots`.
    An eighth,
    `Langlands.GroupScheme.splitTorus.disjoint_positive_rays_fieldBaseChange`,
    assumes a local ring `R`, a smooth affine group scheme `G` over `R`, a
    homomorphism `i` from a standard split torus over `R` to `G`, and two
    fields `k` and `l` that are `R`-algebras. It assumes this disjointness
    for the indivisible positive roots of the base change of `i` to `k` with
    respect to a cocharacter `ν`. It concludes it for the base change of `i`
    to `l` and the cocharacter corresponding to `ν`. Only the joint basis
    reaches it.
  - `Langlands.GroupScheme.RelativeRoot.WeightPartition.restricted_cross_exclusion`,
    `Langlands.GroupScheme.RelativeRoot.weightBlocksBaseChange_disjoint` and
    `Langlands.GroupScheme.RelativeRoot.weightBlocksBaseChange_cross_exclusion`
    concern a family of blocks `Ψ r`. In the first the blocks are subsets
    of an additive structure, and in the other two they are sets of
    characters of a split torus. The first states that the disjointness of a
    block from the additive subsemigroup generated by another is preserved
    by intersecting the blocks with a set. The other two state that the
    disjointness of two blocks, and of a block from the subsemigroup
    generated by another, is preserved by base change to an extension field.
    The filtration and the joint basis reach them, and the exclusion does
    not.
  - `Langlands.GroupScheme.IsConnectedReductive.relativeRootSpan_disjoint_restrictionRange`
    assumes a connected reductive group `G` over a field and a maximal split
    torus `i`. It states that, in the rational vector space spanned by the
    characters of the torus, the span of the relative roots is disjoint from
    the range of the restriction of the rational characters of `G`. Only the
    joint basis reaches it. Its only direct user is
    `IsConnectedReductive.relativeRootSpan_isCompl_restrictionRange`.
- Orthogonal idempotents.
  `Langlands.GroupScheme.MatrixNormOneSplitRank.isInternal_piece`, found by
  search 3, assumes a field `K`, a `K`-algebra `A` and a finite family of
  elements `e i` of `A` with `e i * e j = 0` for `i ≠ j`, `e i * e i = e i`
  and sum `1`. It states that `A` is the internal direct sum of the right
  ideals `e i A`. Its statement contains no torus and no character. Only the
  joint basis reaches it, in the bound for the split rank of the norm-one
  group of a matrix algebra over a division algebra, through
  `bruhatTitsAvailability`, `groupAxiomsExistence`,
  `rootValuationBuildingConstruction`, `affineIwahoriTits`,
  `localRankOneClassification`, `CentralSimpleUnits.matrixNormOneSplitRank`,
  `MatrixNormOneSplitRank.splitRank_le`,
  `MatrixNormOneSplitRank.card_le_of_isClosedSubgroup`,
  `MatrixNormOneSplitRank.sum_finrank_piece` and
  `MatrixNormOneSplitRank.pieceBasis`.
- Double cosets. `Langlands.Geometric.OrderedDoubleCosets.disjoint`, found
  by search 4, is a field of the structure `OrderedDoubleCosets`. It states
  that the orbits of distinct representatives are pairwise disjoint.
  `Langlands.Geometric.OrderedDoubleCosets.closedOrbitLast._proof_2` and
  `Langlands.Geometric.OrderedDoubleCosets.replaceRepresentatives._proof_2`
  are the corresponding auxiliary proofs inside two constructions of such
  structures. Only the filtration reaches the three.
- A decomposition as a hypothesis.
  `Langlands.Algebra.GradedIdealSupport.PositiveGenerationStatement` is one
  of the three definitions of search 5, and
  `Langlands.Algebra.GradedIdealSupport.positiveGeneration` proves it. The
  statement assumes a field `k`, a Noetherian domain `R` that is a
  `k`-algebra, a proper ideal `I` and `k`-submodules `W χ` of `I`, indexed
  by an additive commutative group, that form an internal direct sum and
  are compatible with products. It concludes that the set of indices `χ`
  with `W χ ≠ 0` is the additive subsemigroup generated by the indices `χ`
  for which some element of `W χ` has a nonzero class in `I/I²`. The
  predicate `DirectSum.IsInternal` occurs in it only as this hypothesis. The
  filtration and the joint basis reach the two, and the exclusion does not.
  The filtration reaches `positiveGeneration` by the ordered-product path as
  far as `RelativeRoot.hasOrderedSemigroupProducts_of_unipotent`, then
  `RelativeRoot.unipotentSemigroupOrderedProduct`,
  `RelativeRoot.unipotentSemigroupOrderedProduct_of_solvableIntersection`
  and `CoordinateWeights.coordinateSemigroupComparison`.
- Grading by degree.
  `Langlands.AlgebraicGeometry.projectiveSpaceGradedAlgebra`, found by
  search 6, is the grading of a polynomial ring over a commutative ring by
  the degree of homogeneous polynomials, given by Mathlib's
  `MvPolynomial.gradedAlgebra`. The filtration, the exclusion and the joint
  basis reach it.
- General results on independent families and internal direct sums in
  lattices and modules, found by search 3. None has a `Langlands` name.
  - All four parts: `iSupIndep.comp'`, `iSupIndep.sSupIndep_range`,
    `iSupIndep_range_lsingle`, `LinearIndependent.iSupIndep_span_singleton`,
    `LinearMap.iSupIndep_map`, `sSupIndep.mono`.
  - Only the filtration, the exclusion and the joint basis:
    `DirectSum.Decomposition.isInternal`,
    `DirectSum.IsInternal.submodule_iSupIndep`,
    `DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top`,
    `iSupIndep.comp`, `iSupIndep.map_orderIso`, `iSupIndep.supIndep`,
    `iSupIndep.supIndep'`, `iSupIndep_of_dfinsupp_lsum_injective`,
    `iSupIndep_sUnion_of_directed`, `sSupIndep_iUnion_of_directed`.
  - Only the joint basis: `DirectSum.IsInternal.baseChange`.
- Decompositions of torsion modules into primary parts, found by search 3.
  - Only the filtration, the exclusion and the joint basis:
    `Submodule.isInternal_prime_power_torsion`,
    `Submodule.isInternal_prime_power_torsion_of_is_torsion_by_ideal`,
    `Submodule.isInternal_prime_power_torsion_of_pid`,
    `Submodule.supIndep_torsionBySet_ideal`,
    `Submodule.torsionBySet_isInternal`.
- Independence of subgroups of pairwise coprime orders, found by search 3.
  - Only the joint basis: `MonoidHom.independent_range_of_coprime_order`,
    `Subgroup.independent_of_coprime_order`.
- Topology, metric spaces, measure theory and inner product spaces, found
  by search 4. These pass the filter of that search through words such as
  "space" in their statements.
  - All four parts: `CompletelyNormalSpace.completely_normal`,
    `Disjoint.closure_left`, `Disjoint.closure_right`,
    `SeparatedNhds.disjoint_closure_left`, `SeparatedNhds.disjoint_nhdsSet`,
    `T25Space.t2_5`, `T2Space.t2`.
  - Only steps 1 to 4, the filtration and the exclusion:
    `MeasureTheory.SimpleFunc.map_setToSimpleFunc._proof_1_4` (private, module
    `Mathlib.MeasureTheory.Integral.FinMeasAdditive`), `Pairwise.aedisjoint`.
  - Only the joint basis: `connectedComponent_disjoint`,
    `Metric.sphere_disjoint_ball`.
  - Only the exclusion: `Metric.disjoint_nhds_cobounded`,
    `Submodule.orthogonal_disjoint`.
  - Only the filtration: `Urysohns.CU.disjoint_C_support_lim`.
- Three other theorems found by search 4.
  `Algebra.Generators.disjoint_ker_toKaehler_of_linearIndependent` concerns
  a family `P` of generators of an `R`-algebra `S` and a subfamily `v` of
  them. If the differentials of the generators in `v` are `S`-linearly
  independent in the module of Kähler differentials of `S` over `R`, then
  the kernel of the map from the cotangent space of `P` to that module is
  disjoint from the span of the basis vectors of the cotangent space
  indexed by `v`. `AlgebraicGeometry.disjoint_opensRange_sigmaι` states that the
  images of two distinct components of a coproduct of schemes are disjoint.
  The theorem `disjoint_idComp_of_ne` in the namespace
  `P2MW.S_GoodReductionJacobian_RelativeGroupLaw_exists_isOpenImmersion_irreducibleSpace_range_eq_connectedComponent_finiteIndex.P2mIdentityComponent`
  is declared in a Library module under `Langlands.AnthropicFLT.P2M.Sol`.
  It states that, for a scheme locally of finite type over an algebraically
  closed field with a relative group law, an irreducible component other
  than the identity component is disjoint from it.
  - Only the filtration, the exclusion and the joint basis:
    `Algebra.Generators.disjoint_ker_toKaehler_of_linearIndependent`,
    `AlgebraicGeometry.disjoint_opensRange_sigmaι`,
    `P2MW.S_GoodReductionJacobian_RelativeGroupLaw_exists_isOpenImmersion_irreducibleSpace_range_eq_connectedComponent_finiteIndex.P2mIdentityComponent.disjoint_idComp_of_ne`.
- The 29 theorems of search 5 without `Langlands` names. They are characterizations of the four predicates of search
  3, including automatically generated rewriting lemmas, existence
  statements for independent families of atoms and of simple submodules,
  and one existence statement for the primary decomposition of a torsion
  module.
  - All four parts: `sSupIndep_iff`.
  - Only the filtration, the exclusion and the joint basis:
    `DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top`,
    `exists_sSupIndep_disjoint_sSup_atoms`,
    `exists_sSupIndep_isCompl_sSup_atoms`, `exists_sSupIndep_of_sSup_atoms`,
    `exists_sSupIndep_of_sSup_atoms_eq_top`,
    `Finset.supIndep_iff_disjoint_erase`, `Finset.supIndep_pair`,
    `Finset.supIndep_pair._simp_1_1` (private, module
    `Mathlib.Order.SupIndep`),
    `IsSemisimpleModule.exists_linearEquiv_dfinsupp`,
    `IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top`,
    `IsSemisimpleModule.finite_tfae`, `iSupIndep_comp_coe_iff_supIndep`,
    `iSupIndep_def`, `iSupIndep_def'`,
    `iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero`,
    `iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero._simp_1_1` (private, module
    `Mathlib.LinearAlgebra.DFinsupp`), `iSupIndep_iff_forall_dfinsupp`,
    `iSupIndep_iff_forall_dfinsupp._simp_1_1` (private, module
    `Mathlib.LinearAlgebra.DFinsupp`), `iSupIndep_iff_supIndep`,
    `Module.End.independent_genEigenspace._simp_1_1` (private, module
    `Mathlib.LinearAlgebra.Eigenspace.Basic`),
    `Module.End.independent_genEigenspace._simp_1_2` (private, module
    `Mathlib.LinearAlgebra.Eigenspace.Basic`), `sSupIndep_iff_finite`,
    `Submodule.exists_isInternal_prime_power_torsion_of_pid`.
  - Only the filtration: `DirectSum.isInternal_ne_bot_iff`,
    `DirectSum.isInternal_ne_bot_iff._simp_1_1` (private, module
    `Mathlib.Algebra.DirectSum.Module`), `iSupIndep_ne_bot`,
    `iSupIndep_ne_bot._simp_1`, `iSupIndep_ne_bot._simp_1_1` (private, module
    `Mathlib.Order.SupIndep`).

#### Other linear independence results

Search 1 finds 161 theorems. They are all named in this section, as
follows.

- Thirteen are results of the first three subsections. They are
  `linearIndependent_monoidHom`, `linearIndependent_algHom_toLinearMap`,
  `linearIndependent_toLinearMap`,
  `Langlands.LinearAlgebra.GaloisFixedBasis.linearIndependent_automorphisms`,
  `Langlands.GroupScheme.Descent.galoisFunctions_linearIndependent`,
  `linearIndepOn_isGroupLikeElem`, `linearIndep_groupLikeVal`,
  `Langlands.GroupLike.basisOfSpan._proof_1`,
  `Langlands.GroupScheme.Unipotent.groupLikeBasis._proof_1`,
  `Langlands.GroupScheme.CharacterLattice.linearIndepOn_of_comul`,
  `Langlands.GroupScheme.CharacterLattice.linearIndependent_out_adjoin`,
  `Langlands.GroupScheme.CharacterLattice.linearIndependent_out_field` and
  `Langlands.GroupScheme.CharacterUnits.linearIndependent_unit`. Of these,
  `GaloisFixedBasis.linearIndependent_automorphisms` and
  `Descent.galoisFunctions_linearIndependent` are two of the direct users of
  `linearIndependent_monoidHom` listed above. Both state that, for a field
  `L` that is an algebra over a field `K`, the `K`-algebra automorphisms of
  `L` are `L`-linearly independent as functions `L → L`. Both apply
  `linearIndependent_monoidHom` to `L →* L`. The theorems
  `GroupLike.basisOfSpan._proof_1` and
  `Unipotent.groupLikeBasis._proof_1` state that the family `GroupLike.val`
  of a coalgebra over a field is linearly independent. They are the
  auxiliary proofs inside the definitions `GroupLike.basisOfSpan` and
  `Unipotent.groupLikeBasis`, the users of `linearIndep_groupLikeVal` named
  above. Only the joint basis reaches
  `GaloisFixedBasis.linearIndependent_automorphisms` and
  `Unipotent.groupLikeBasis._proof_1`. The filtration, the exclusion and
  the joint basis reach the other eleven.
- Three concern Galois actions. Artin's lemma
  `FixedPoints.linearIndependent_smul_of_linearIndependent` assumes a group
  `G` acting on a field `F` by ring automorphisms. It states that a finite set of elements `x` of
  `F` that is linearly independent over the fixed field gives `F`-linearly
  independent orbit functions `g ↦ g • x` on `G`. The filtration, the
  exclusion and the joint basis reach it, through `FixedPoints.rank_le_card`
  in the proof of `FixedPoints.finrank_eq_card`.
  `Langlands.Algebra.GaloisTwistedMatrix.linearIndependent_of_le_twistedFixed`
  and `Langlands.Algebra.GaloisTwistedMatrix.linearIndepOn_of_le` assume a
  Galois extension `K` of a field `k` and a family `P` of invertible
  matrices over `K` indexed by the Galois group. The first states that a
  family of matrices in the fixed space `twistedFixed P` of the twisted
  action that is linearly independent over `k` is linearly independent over
  `K`. The second states this for a set of matrices contained in a
  `k`-subalgebra of the matrix algebra that is contained in
  `twistedFixed P`. Only the joint basis reaches these two.
- Two are described in the previous subsection:
  `Langlands.GroupScheme.SplitPinning.linearIndependent_normalizedPathVector`
  and `iSupIndep.linearIndependent`.
- Two concern frames and bases used in weight constructions.
  - `Langlands.GroupScheme.CayleyDatum.WeightedFrame.linearIndependent`
    states that the vectors `F.vec` of a weighted frame `F` of a Cayley
    datum over a field are linearly independent. The proof pairs them with
    the dual frame by the bilinear form of the datum. Its closure contains
    none of the five character theorems and none of the decomposition
    theorems `isInternal_of_finsupp`,
    `isInternal_weightSpace_of_isSplitTorus`,
    `LieKolchin.iSupIndep_weightSpace` and
    `Module.End.independent_genEigenspace`. Its only direct user is
    `CayleyDatum.WeightedFrame.span_eq_top`, reached through
    `bruhatTitsAvailability`, `groupAxiomsExistence`,
    `rootValuationBuildingConstruction`, `affineIwahoriTits`,
    `localRankOneClassification`, `localRankOneTitsIndex`,
    `localRankOneTitsIndexReductionToE6D4`, `localRankOneTitsIndexReduction`,
    `isotropicCayleyAutomorphismRank`,
    `CayleyDatum.splitRank_eq_two_of_peirceFrame`,
    `PeirceFrame.exists_grading`, `WeightedFrame.toGrading`,
    `WeightedFrame.sum_projLin` and `WeightedFrame.sum_coord_smul`. Only
    the joint basis reaches it.
  - The private theorem
    `Langlands.GroupScheme.Quaternionic.FirstKindInvolution.basisOfProjector._proof_1`
    of the module `Langlands.GroupScheme.Quaternionic.CocharacterWeightBasis`
    states that the subfamily of a basis of a vector space selected by a
    predicate on the indices is linearly independent. Only the joint basis
    reaches it.
- Forty-two concern roots and coroots as vectors. Each states that a family
  or a set of roots, of coroots, of images of roots under a linear map, of
  explicit integer vectors, or of affine functions or their linear parts is
  linearly independent. The ring is `ℤ`, `ℚ`, `ℝ`, the coefficient ring `R`
  of a root pairing, or an ordered ring `S` in which a root pairing takes
  its values. The simple relative roots of a torus are characters of the
  torus. These statements concern them as elements of the character
  lattice, or of the rational vector space that it spans. They are not
  statements about the independence of characters as functions on a group.
  The 31 with `Langlands` names are the following. In them `toRat` is the
  map from a lattice to the rational vector space that it spans, a *base*
  of a root datum `P` is a term of `RootPairing.Base P`, and the roots or
  coroots *of a base* are those indexed by its support.
  - Only the filtration and the joint basis:
    `Langlands.GroupScheme.HasRelativeRootSystem.linearIndependent_simpleRelativeRoots`.
    It assumes a homomorphism `i` from a split torus `T` to an affine group
    scheme over a field whose underlying morphism of schemes is a
    monomorphism, with `HasRelativeRootSystem i`, and a cocharacter `ν` of
    `T` with `IsGenericCocharacter i ν`. It states that the images
    under `toRat` of the simple relative roots `simpleRelativeRoots i ν` are
    `ℚ`-linearly independent.
  - Only the joint basis, simple relative roots and simple roots of group
    schemes over a field.
    - `Langlands.GroupScheme.RelativeRootReflectionData.linearIndependent_simpleRelativeRoots`
      has the same conclusion. It assumes a homomorphism `i` from a split
      torus to an affine group scheme whose underlying morphism of schemes
      is a monomorphism, a term of `RelativeRootReflectionData i`, finitely
      many relative roots and a generic cocharacter `ν`.
    - `Langlands.GroupScheme.simpleRelativeRootBasisOfLinearIndependent._proof_2`
      assumes this conclusion as a hypothesis, for a homomorphism `i` from a
      commutative group scheme to an affine group scheme and a cocharacter
      `ν`. It states that the vectors `simpleRelativeRootVector i ν` of the
      rational span of the relative roots are `ℚ`-linearly independent.
    - `Langlands.GroupScheme.LeviGluing.linearIndependent_simpleRoots`
      assumes an affine group scheme `G` locally of finite type, a
      homomorphism `i` from a split torus `T` to `G`, a root datum `P` on
      the character and cocharacter lattices of `T` with
      `IsRootDatumOf i P`, and a generic cocharacter `ν`. It states that
      the simple relative roots `simpleRelativeRoots i ν` are
      `ℤ`-linearly independent in the character lattice.
    - `Langlands.GroupScheme.SplitPinning.linearIndependent_toRat_simpleRoot`
      states that, for a split pinning `p` of an affine group scheme, the
      images under `toRat` of the roots of the base of `p` are
      `ℚ`-linearly independent.
  - Only the joint basis, split orthogonal groups. Let `P` be a root datum
    on the character and cocharacter lattices of the standard split torus of
    rank `n` over a field.
    - `Langlands.GroupScheme.OddOrthogonalMatrix.TypeBNumbering.base._proof_1`,
      `Langlands.GroupScheme.OddOrthogonalMatrix.TypeBNumbering.base._proof_2`,
      `Langlands.GroupScheme.OddOrthogonalMatrix.TypeBNumbering.linearIndependent_coroot_simpleIndex`
      and
      `Langlands.GroupScheme.OddOrthogonalMatrix.TypeBNumbering.linearIndependent_root_simpleIndex`
      assume that `P` is a root datum of the torus
      `OddOrthogonalMatrix.identityTorus`, in the sense of `IsRootDatumOf`.
      They state that the roots and the coroots of `P` on the set
      `simpleSupport`, and the coroots and the roots numbered by
      `simpleIndex`, are `ℤ`-linearly independent.
    - `Langlands.GroupScheme.OrthogonalMatrix.TypeDNumbering.base._proof_2`,
      `Langlands.GroupScheme.OrthogonalMatrix.TypeDNumbering.base._proof_3`,
      `Langlands.GroupScheme.OrthogonalMatrix.TypeDNumbering.linearIndependent_coroot_simpleIndex`
      and
      `Langlands.GroupScheme.OrthogonalMatrix.TypeDNumbering.linearIndependent_root_simpleIndex`
      are the corresponding statements for
      `OrthogonalMatrix.identityTorus`. The first three assume `3 ≤ n` and
      the fourth assumes `2 ≤ n`.
  - Only the joint basis, explicit vectors of `Fin n → ℤ`.
    `Langlands.TypeBNumberedVectors.linearIndependent_simpleWithLast`
    states that the differences `e i - e (i + 1)` of consecutive coordinate
    vectors, together with `d` times the last coordinate vector, are
    `ℤ`-linearly independent for `0 < d`.
    `Langlands.TypeBNumberedVectors.linearIndependent_simple` and
    `Langlands.TypeBNumberedVectors.linearIndependent_simpleCoroot` are the
    cases `d = 1` and `d = 2`.
    `Langlands.TypeDNumberedVectors.linearIndependent_simple` assumes
    `2 ≤ n`. It states the `ℤ`-linear independence of the same differences
    together with the sum of the last two coordinate vectors.
  - Only the joint basis, root data and root pairings without a group.
    - `Langlands.IntegralWeylVector.corootBasis._proof_1` and
      `Langlands.RootDatumSimpleCorootEquiv.simpleCorootBasis._proof_1`
      state that the coroots of a base of a root datum are `ℤ`-linearly
      independent. `RootPairing.Base.integralBasis._proof_1` (private,
      module `Langlands.GroupScheme.Rational.SimpleRootValueCharacter`)
      states this for the roots of a base of a root datum.
    - `Langlands.LinearAlgebra.IntegralRationalRootBase.linearIndependent_transport`
      and `Langlands.LinearAlgebra.IntegralRationalRootBase.base._proof_1`
      assume a root pairing `P` over `ℤ`, a root pairing `Q` over `ℚ` and a
      bijection `e` of their index types. They assume an injective additive
      map `f` from the weight module of `P`, and a `ℚ`-linear map `g` from
      the weight space of `Q`, to a rational vector space, with
      `f (P.root j) = g (Q.root (e j))` for every index `j`. The first
      states that the roots of `Q` with indices `e (a l)` are `ℚ`-linearly
      independent whenever the roots of `P` with indices `a l` are
      `ℤ`-linearly independent. The second states that the roots of `Q`
      indexed by the image under `e` of the support of a base of `P` are
      `ℚ`-linearly independent.
    - `Langlands.LinearAlgebra.RootDatumZeroFace.FaceDatum.linearIndepOn_coroot`
      and
      `Langlands.LinearAlgebra.RootDatumZeroFace.FaceDatum.linearIndepOn_root`
      assume root data `P` and `Q`, a base `b` of `P`, an element `ν` of the
      coweight lattice of `P` and a term `F` of `FaceDatum P b ν Q`. They
      state that the coroots and the roots of `Q` indexed by `F.baseSupport`
      are `ℤ`-linearly independent. The index type of `Q` is finite, and
      for the roots that of `P` as well.
    - `Langlands.LinearAlgebra.SimplyConnectedRootDatum.base._proof_1` and
      `Langlands.LinearAlgebra.SimplyConnectedRootDatum.base._proof_2`
      assume a root datum `P` with finitely many roots and a base `B` of
      `P`. The first also assumes that the coroot lattice has finite index
      in the coweight lattice. It states that the restrictions to the coroot
      lattice of the roots of `B`, their images under `weightMap P`, are
      `ℤ`-linearly independent. The second states that the coroots of the
      root datum `SimplyConnectedRootDatum.rootDatum P` indexed by the
      support of `B` are `ℤ`-linearly independent.
    - `Langlands.RootDatumHomBase.mapBase._proof_1` and
      `Langlands.RootDatumHomBase.mapBase._proof_2` assume a homomorphism
      `f` from a root datum `P` to a root datum `Q` and a base `B` of `P`.
      They state that the roots and the coroots of `Q` indexed by the image
      of the support of `B` under the index bijection of `f` are
      `ℤ`-linearly independent. The first also assumes that the weight map
      of `f` is injective.
  - Only the joint basis, affine functions. Let `A` be an affine space over
    a real vector space.
    - `Langlands.Geometry.Building.AffineRootSystem.IsAffineRootSystemWithRankZero.linearIndependent_simpleAffineRoots`
      assumes a set `Ψ` of affine functions `A → ℝ` with
      `IsAffineRootSystemWithRankZero Ψ` and `IsIrreducibleRoots Ψ`, and a
      point `c` of `A` that is regular for `Ψ`. It states that the simple
      affine roots of the facet of `c` are `ℝ`-linearly independent as
      affine functions.
    - `Langlands.Geometry.Building.AffineRootSystem.linearIndependent_linear_ne`
      assumes that `A` is nonempty and a finite `ℝ`-linearly independent
      family of affine functions `f i : A → ℝ`. It assumes a relation
      `∑ a i • (f i).linear = 0` among their linear parts and an index `i₀`
      with `a i₀ ≠ 0`. It states that the linear parts of the `f i` with
      `i ≠ i₀` are `ℝ`-linearly independent.
  - Only steps 1 to 4:
    `Langlands.GroupScheme.linearIndependent_simpleRelativeRoots_of_standardCocharacter_exists`.
    It assumes a homomorphism `i` from a commutative group scheme `T` to an
    affine group scheme over a field and a cocharacter `ν` of `T`. It
    assumes that every subset `J` of `simpleRelativeRoots i ν` has a
    cocharacter `zeta` with `IsStandardCocharacter i ν J zeta`. It states
    that the simple relative roots are `ℤ`-linearly independent in the
    character lattice of `T`.

  `Langlands.GroupScheme.linearIndependent_simpleRelativeRoots_of_standardCocharacter_exists`
  is the exception described at the beginning of this section. The closure
  of steps 1 to 4 and the closure of the extraction with the joint basis as
  a hypothesis contain it. The eleven others are theorems of Mathlib on a
  root pairing `P` with commutative coefficient ring `R`.
  - Only the filtration and the joint basis:
    `RootPairing.linearIndepOn_root_baseOf` and
    `RootPairing.linearIndepOn_root_baseOf'`. Both assume that the index
    type is finite and that `P` is crystallographic. They concern the set
    `IsAddIndecomposable.baseOf P.root f` of indices attached to an additive
    map `f` that vanishes on no root. The first assumes that `R` is a field
    of characteristic zero, that `P` is a root system and that `f` takes
    values in `ℚ`. It states that the roots with these indices are
    `R`-linearly independent. The second assumes that `R` is a domain and a
    commutative ring `S` with a linear order for which it is a strict
    ordered ring. It assumes that `R` is an `S`-algebra with faithful scalar
    multiplication, that the two modules of `P` are `S`-modules compatibly
    with their `R`-module structures, that `P` takes its values in `S`
    (`P.IsValuedIn S`) and that `f` is `S`-linear with values in `S`. It
    states that these roots are `S`-linearly independent.
  - Only the joint basis.
    - `RootPairing.Base.linearIndepOn_root` and
      `RootPairing.Base.linearIndepOn_coroot` are fields of the structure
      `RootPairing.Base`: the roots and the coroots of a base are
      `R`-linearly independent.
    - `RootPairing.Base.linearIndependentInt` assumes that `R` has
      characteristic zero. It states that the roots of a base are
      `ℤ`-linearly independent as elements of the `ℤ`-span of the roots.
    - `RootPairing.Base.map._proof_2` and `RootPairing.Base.map._proof_3`
      assume a base of `P` and an equivalence from `P` to a root pairing
      `P₂` over `R`. They state that the roots and the coroots of `P₂`
      indexed by the image of the support are `R`-linearly independent.
    - `RootPairing.Base.mk'._proof_1` and `RootPairing.Base.mk'._proof_2`
      assume that `R` is a field, that the index type is finite and that
      the roots indexed by a set `s` are `R`-linearly independent. They
      state the `R`-linear independence of the roots and of the coroots
      indexed by `s` regarded as a finite set. The second also assumes that
      `R` has characteristic zero and that `P` is crystallographic.
    - `RootPairing.IsReduced.linearIndependent` assumes that `P` is
      reduced. It states that two roots `P.root i` and `P.root j` with
      `i ≠ j` and `P.root i ≠ -P.root j` are `R`-linearly independent.
    - `RootPairing.linearIndepOn_coroot_iff_aux` (private, module
      `Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate`) assumes that
      `R` is a domain, that the index type is finite and that `P` is
      anisotropic (`P.IsAnisotropic`). It states that the coroots indexed
      by a set `s` are `R`-linearly independent when the roots indexed by
      `s` are.
- Nine other Library theorems.
  - `Langlands.AlgebraicGeometry.ProjectiveSpace.degreeOneBasis._proof_1`
    states that the variables of a polynomial ring are linearly independent.
  - The private theorem
    `Langlands.LinearAlgebra.independent_of_fullFlag_steps` of the module
    `Langlands.LinearAlgebra.FullFlagSolvable` assumes a monotone family of
    subspaces `F 0, …, F n` of a vector space over a field and vectors `v i`
    with `v i` in `F (i + 1)` and not in `F i`. It states that the `v i` are
    linearly independent. `Langlands.LinearAlgebra.fullFlagBasis._proof_2`
    assumes a monotone family of subspaces `F 0, …, F N` of `Fin N → K`,
    for a field `K`, with `F j` of dimension `j`. It states that the vectors
    `fullFlagVector` of this family are linearly independent. The
    filtration, the exclusion and the joint basis reach these three
    theorems.
  - `Langlands.CommutativeAlgebra.GeometricallyReducedSeparatingBasis.linearIndependent_pow`
    assumes a field `k` of prime characteristic `p` and a nontrivial
    commutative `k`-algebra that is geometrically reduced. It states that
    the `p`-th powers of a `k`-linearly independent family indexed by a
    finite type are `k`-linearly independent.
  - `Langlands.GroupScheme.IntegralModel.Smoothening.Termination.linearIndependent_dif_generic`
    assumes a domain `R` with fraction field `K`, a commutative `R`-algebra
    `C` with an augmentation `ε : C → R`, and a commutative `K`-algebra `E`
    with an augmentation `eE : E → K`. It assumes an injective homomorphism
    of `R`-algebras `ι : C → E` that is compatible with the augmentations
    and such that every element of `E` has a multiple by a nonzero element
    of `R` in the image of `ι`. It also assumes that the cotangent module
    `Cot ε` has no `R`-torsion. For finitely many elements `x i` of the
    augmentation ideal of `ε` whose differentials `dif ε (x i)` are
    `R`-linearly independent, it states that the differentials
    `dif eE (ι (x i))` are `K`-linearly independent.
  - `Langlands.GroupScheme.KneserThree.Quaternion.linearIndependent_quadVectors`
    assumes a field `K` in which `2 ≠ 0`, a central division `K`-algebra `D`
    of dimension `4`, an involution of the first kind on `D` whose symmetric
    subspace has dimension `3`, and a nonzero symmetric element `μ` of `D`.
    It states that the four elements `quadVectors` of `D` are `K`-linearly
    independent.
  - `Langlands.GroupScheme.SU3Root.CoordinateData.linearIndependent_center_traceOne`
    and
    `Langlands.GroupScheme.SU3Root.IsRamifiedQuadraticValuation.linearIndependent_one_uniformizer`
    each assume a separable quadratic extension of fields. They state that
    two elements of the larger field are linearly independent over the
    smaller one. In the first these are the elements `center` and
    `traceOne` of a `CoordinateData`. In the second they are `1` and the
    uniformizer of a valuation satisfying `IsRamifiedQuadraticValuation`.
  - `Langlands.PermutationBasis.complementBasis._proof_1` states that the
    subfamily of a basis of a module over a commutative ring indexed by a
    set of indices is linearly independent. Only the joint basis reaches
    these six theorems.
- Ninety other theorems without `Langlands` names. They are general results on linearly independent families and bases:
  restriction, images under injective maps, unions, quotients, extension
  and restriction of scalars, localization, flat modules, tensor products,
  exact sequences, dual families, bilinear forms and orthonormal families.
  They also include results on powers of an element, polynomial variables,
  algebraically independent families, Kähler differentials, exterior
  powers, purely inseparable extensions and linearly disjoint subalgebras.
  - All four parts: `LinearIndependent.codRestrict`, `LinearIndependent.comp`,
    `LinearIndependent.linearIndepOn_id`,
    `LinearIndependent.map_of_injective_injectiveₛ`,
    `LinearIndependent.of_comp`, `LinearIndependent.of_subsingleton'`,
    `LinearIndependent.sum_type`, `linearIndependent_empty`,
    `linearIndependent_empty_type`, `linearIndependent_of_subsingleton`,
    `linearIndependent_span`, `LinearIndepOn.id_image`,
    `LinearIndepOn.id_imageₛ`, `LinearIndepOn.image`,
    `LinearIndepOn.image_of_comp`, `LinearIndepOn.insert`,
    `LinearIndepOn.linearIndependent`,
    `LinearIndepOn.linearIndependent_restrict`,
    `LinearIndepOn.linearIndepOn_extend`, `LinearIndepOn.mono`,
    `LinearIndepOn.of_subsingleton`, `LinearIndepOn.singleton`,
    `LinearIndepOn.singleton'`, `LinearIndepOn.union`, `linearIndepOn_empty`,
    `linearIndepOn_iUnion_of_directed`, `linearIndepOn_of_finite`,
    `linearIndepOn_sUnion_of_directed`, `Module.Basis.extend._proof_2`,
    `Module.Basis.linearIndependent`, `Module.Basis.ofSpan._proof_1`,
    `Module.Basis.ofVectorSpaceIndex._proof_1`,
    `Module.IsLocalRing.linearIndependent_of_flat`.
  - Only the filtration, the exclusion and the joint basis:
    `AdjoinRoot.powerBasisAux._proof_2`,
    `Algebra.SubmersivePresentation.basisKaehlerOfIsCompl._proof_5`,
    `Algebra.SubmersivePresentation.linearIndependent_aeval_val_pderiv_relation`,
    `AlgebraicIndependent.linearIndependent`,
    `exteriorPower.ιMulti_family_linearIndependent_ofBasis`,
    `LinearIndependent.finCons'`,
    `LinearIndependent.linearIndependent_of_exact_of_retraction`,
    `LinearIndependent.localization`, `LinearIndependent.map`,
    `LinearIndependent.map'`, `LinearIndependent.map_injOn`,
    `LinearIndependent.map_of_injective_injective`,
    `LinearIndependent.of_isLocalizedModule`,
    `LinearIndependent.of_isLocalizedModule_of_isRegular`,
    `LinearIndependent.of_pairwise_dual_eq_zero_one`,
    `LinearIndependent.of_subsingleton`, `LinearIndependent.restrict_scalars`,
    `LinearIndependent.restrict_scalars'`,
    `LinearIndependent.tmul_of_isDomain`,
    `linearIndependent_finset_map_embedding_subtype`, `linearIndependent_pow`,
    `LinearIndepOn.id_insert'`, `LinearIndepOn.insert'`,
    `LinearIndepOn.tmul_of_isDomain`, `Module.Basis.extendLe._proof_2`,
    `Module.Basis.mkFinCons._proof_3`, `Module.Basis.ofSplitExact._proof_3`,
    `Module.Basis.ofVectorSpaceIndex.linearIndependent`,
    `MvPolynomial.linearIndependent_X`.
  - Only the exclusion and the joint basis: `LinearIndependent.units_smul`,
    `Module.Basis.unitsSMul._proof_1`.
  - Only the filtration and the joint basis:
    `linearIndependent_of_top_le_span_of_card_eq_finrank`,
    `linearIndependent_of_top_le_span_of_card_le_finrank`,
    `LinearMap.BilinForm.linearIndependent_of_pairwise_le_zero`,
    `Module.Basis.restrictScalars._proof_1`.
  - Only the joint basis: `Algebra.adjoin.powerBasisAux._proof_7`,
    `IsLocalization.linearIndepOn_finsetIntegerMultiple`,
    `LinearIndependent.linearIndepOn`, `LinearIndependent.linearIndepOn_univ`,
    `LinearIndependent.map_of_isPurelyInseparable_of_isSeparable`,
    `LinearIndependent.map_of_surjective_injective`,
    `LinearIndependent.map_of_surjective_injectiveₛ`,
    `LinearIndependent.map_pow_expChar_pow_of_fd_isSeparable` (private, module
    `Mathlib.FieldTheory.PurelyInseparable.PerfectClosure`),
    `LinearIndependent.map_pow_expChar_pow_of_isSeparable`,
    `LinearIndependent.map_pow_expChar_pow_of_isSeparable'`,
    `LinearIndepOn.map_injOn`, `LinearIndepOn.of_comp`,
    `LinearIndepOn.union_id_of_quotient`, `LinearIndepOn.union_of_quotient`,
    `Module.Basis.extendOfIsLattice._proof_4`,
    `Module.Basis.ofIsLocalizedModule._proof_2`,
    `Module.Flat.linearIndependent_one_tmul`,
    `Subalgebra.LinearDisjoint.linearIndependent_left_of_flat`,
    `Subalgebra.LinearDisjoint.linearIndependent_left_of_flat_of_commute`,
    `Subalgebra.LinearDisjoint.linearIndependent_right_of_flat`.
  - Only the exclusion: `Orthonormal.linearIndependent`,
    `OrthonormalBasis.mk._proof_2`.

Further results found by name are not results of search 1. They are
`Langlands.GroupScheme.TorusLinearization.FrobIndep.eq_zero_of_sum_smul_mem`
and the results below. The first concerns a finite set `G` of polynomials in
finitely many variables over a field `k` of prime characteristic `p` with no
nontrivial relation `∑ ψ_g(g) = 0` through additive polynomials `ψ_g` in one
variable (`FrobIndep G`). It states that a linear combination of the
elements of `G` with coefficients in `k` that lies in the span of the powers
`g ^ p ^ r`, with `g` in `G` and `r ≥ 1`, has all its coefficients zero. The
others are the results
`Langlands.GroupScheme.StarActionIndependence.starActionIndependence` and
`Langlands.GroupScheme.titsIndexIndependence`, with the lemmas in the
namespaces `StarActionIndependence` and `TitsIndexIndependence`, which state
that the star action and the Tits index do not depend on choices. Mathlib's
`sum_hom_units_eq_zero`, also reached, is an orthogonality relation: for a
finite group `G` and a commutative domain `R`, the values of a nontrivial
homomorphism `G →* R` sum to zero.

### Geometric lemma

`Langlands.Aubert.General.RationalPointFamily.exists_pointInducedJacquetGeometricFiltration`
is the geometric lemma (Renard VI.5.1) for the rational data. It gives a finite
filtration of `r_J(i_I σ)` for every smooth `σ`, whose grades are isomorphic to
the `geometricTermFunctor` images of `σ` at minimal double-coset
representatives. Its only reachable user is
`rationalCuspidalExtractionInputs_of_specialVertexInputs`, inside the
extraction theorem. Its proof reaches `commutativeVectorClassification` and
`dynamicCentralizerReductive`, as described above.
[Filtration](RationalInducedJacquetGeometricFiltration.md)

### Adjointness

- `Langlands.Aubert.General.FirstAdjointness.equiv` is first adjointness
  (Frobenius reciprocity) for normalized induction from a semidirect
  decomposition with closed unimodular radical in a locally compact
  nonarchimedean group. Its only reachable user is
  `Langlands.Aubert.General.hom_eq_zero_of_isCuspidalFor_of_induction`,
  which `pointLeviStandardInductionCuspidalExclusion_of_specialVertexInputs`
  applies to proper standard inductions inside a Levi.
  [First adjointness](FirstAdjointness.md)
- `Langlands.Jacquet.CharacterReciprocity.evaluation` and its lemmas
  `evaluation_covariance` and `evaluation_translate` (module
  `Langlands.Representation.Jacquet.ReciprocityProof`) are used only as the
  evaluation maps inside first adjointness.
- No second adjointness theorem is reachable. Other reachable names with
  "adjoint" are Mathlib category-theory adjunctions used as infrastructure,
  such as forgetful functors and sheafification, and algebraic-group notions
  such as adjoint groups, adjoint quotients and adjoint representations.

## Sources

The target formalizes, for one object, the first sentence of the corrected
proof in A.-M. Aubert, *Erratum*, Trans. AMS 348 (1996), p. 4687
(`aubert-1996-duality-erratum`). The input proposition formalizes D. Renard,
*Représentations des groupes réductifs p-adiques*, French edition dated
9 July 2026 (`renard-2026-representations-groupes-reductifs-padiques`),
Proposition VI.5.3(ii),(iii) (printed p. 173), as applied in the proof of
Théorème VI.5.4 (printed p. 174). The source translations are in
[`SupportCategoryStatements.md`](SupportCategoryStatements.md),
[`RationalSupportCategoryTargets.md`](RationalSupportCategoryTargets.md) and
[`RationalCuspidalJacquetFactorProof.md`](RationalCuspidalJacquetFactorProof.md).
This module adds no literature claim.
