# Association of actual rational cuspidal support data: proof

Module `Langlands.Representation.Aubert.General.RationalCuspidalSupportAssociationProof`,
namespace `Langlands.Aubert.General.RationalPointFamily`.

The type of `rationalCuspidalSupportAssociation` is the entire proposition
`Langlands.Aubert.General.RationalPointFamily.RationalCuspidalSupportAssociationStatement.{u, v}`
of the module `Langlands.Representation.Aubert.General.RationalSupportCategoryTargets`,
at independent universes `u` and `v`. The theorem has no hypotheses of its own.
It depends on the axioms `propext`, `Classical.choice` and `Quot.sound`.
[Statement](RationalSupportCategoryTargets.md)
[Generic target](SupportCategoryStatements.md)

## What is proved

The statement quantifies over every field `k : Type u` with `ValuativeRel`,
`TopologicalSpace` and `IsNonarchimedeanLocalField`, so positive
characteristic is included. It also quantifies over every connected reductive
group scheme `G` over `Spec k`, including nonsplit and non-quasi-split groups.
The group is the literal rational-point group `RationalPoint k G.X` with its
canonical evaluation topology `pointTopology`, under the `LocallyCompactSpace`,
`NonarchimedeanGroup` and `T2Space` premises for that topology. The data are
an actual maximal split torus `i` and generic cocharacter `ν`, with the
literal labels `SimpleRoot i ν` and the standard families `parabolic i ν`,
`levi i ν` and `unipotent i ν`. The displayed premises are kept:

* `hStandard` and `hInter` for the standard families and their intersections;
* `hRoots` for the relative root system;
* `hN` and `hZ` for the normalizer and centralizer comparisons;
* `hU` and `hM` for closedness of the standard unipotent radicals and Levis.

Empty subsets of simple roots and relative rank zero are included.

Let `π` be an irreducible smooth complex representation of the group. Let
`(I, σ)` and `(I', σ')` be two data where `σ` on `levi i ν I` and `σ'` on
`levi i ν I'` are irreducible and satisfy `IsLeviCuspidal`, the vanishing of
every proper standard Jacquet restriction inside the respective Levi. Suppose
that `π` is an actual subquotient of both normalized inductions `i_I σ` and
`i_I' σ'`. The theorem then gives one rational point `n` that supplies all
three conclusions:

* `rootAssociation i ν hN hZ I I' n`. This says that `n` lies in the normalizer
  of `torusPoints i`, and that the class of `n` in the normalizer modulo the
  full centralizer maps `rootSet i ν I` onto `rootSet i ν I'` under
  `weylCharacterAction`.
* A witness `hn : ∀ x, x ∈ levi i ν I' ↔ n⁻¹ * x * n ∈ levi i ν I`.
* `Nonempty (σ' ≅ (conjugationFunctor n hn).obj σ)`. Here the transported
  representation acts by `x ↦ σ(n⁻¹ * x * n)` on `levi i ν I'` through the
  same `hn`.

The representation carriers have universe `max (u + 1) v`. No finite-length,
admissibility, finite-generation, exactness, compactness, endpoint or
compact-limit premise is added. Equality of induced classes and finite
length of the inductions are not used.
[Root action](RationalWeylRootAction.md)
[Conjugation transport](Parabolic.md)

## Proof

The Lean term applies the published reduction to the published extraction
theorem.

```
rationalCuspidalSupportAssociation_of_cuspidalJacquetFactorExtraction
  rationalCuspidalJacquetFactorExtraction
```

- `rationalCuspidalSupportAssociation_of_cuspidalJacquetFactorExtraction`
  (module `RationalCuspidalSupportAssociationReduction`) proves
  `RationalCuspidalJacquetFactorExtractionStatement.{u, v} →
  RationalCuspidalSupportAssociationStatement.{u, v}`.
  [Reduction](RationalCuspidalSupportAssociationReduction.md)
- `rationalCuspidalJacquetFactorExtraction` (module
  `RationalCuspidalJacquetFactorProof`) proves
  `RationalCuspidalJacquetFactorExtractionStatement.{u, v}` with no hypothesis.
  Let `σ` on `levi i ν I` and `τ` on `levi i ν J` be irreducible and
  `IsLeviCuspidal`, and let `π` be a subquotient of `i_I σ`. If `τ` is an
  actual subquotient of `r_J π`, the theorem gives `n` and `hn` with
  `rootAssociation i ν hN hZ I J n` and
  `Nonempty (τ ≅ (conjugationFunctor n hn).obj σ)`.
  [Extraction](RationalCuspidalJacquetFactorProof.md)

The reduction works as follows.

1. It introduces the rational-point data, the canonical topology, the
   displayed premises and the finite simple-root enumeration
   `simpleRelativeRootFintype`. It then applies the generic theorem
   `Langlands.Aubert.General.cuspidalSupportAssociationTarget_of_cuspidalJacquetFactors`
   (module `CuspidalJacquetFactorAssociationReduction`) to the standard
   families. That theorem's arguments are supplied as follows. The
   semidirect decompositions come from
   `isSemidirectDecomposition_of_standardCocharacterStatement` and
   `isSemidirectDecomposition_in_levi`. The association predicate is
   `rootAssociation i ν hN hZ`. The extraction is the specialized extraction
   statement. The inverse and product laws are `rootAssociation_inv` and
   `rootAssociation_mul` (module `RootAssociationComposition`).
   [Generic reduction](CuspidalJacquetFactorAssociationReduction.md)
   [Root composition](RootAssociationComposition.md)
2. For the irreducible `π`, irreducibility makes the carrier nontrivial.
   `exists_irreducible_cuspidal_jacquet_subquotient` (module
   `RationalCuspidalJacquetSubquotient`) gives a standard index `J` and an
   irreducible `IsLeviCuspidal` representation `τ` of `levi i ν J` that is
   an actual subquotient of `r_J π`. It chooses `J` of minimal cardinality
   with nonzero Jacquet module, then an irreducible subquotient of that
   module. Cuspidality passes to subquotients by
   `IsLeviCuspidal.of_isSubquotient`.
   [Common factor](RationalCuspidalJacquetSubquotient.md)
3. Extraction applied to `(I, σ)` and to `(I', σ')` with the same `τ` gives
   `n₁, hn₁, e₁ : τ ≅ n₁ · σ` with `rootAssociation I J n₁`, and
   `n₂, hn₂, e₂ : τ ≅ n₂ · σ'` with `rootAssociation I' J n₂`.
4. `associatedData_of_common_conjugate` uses the single representative
   `n₂⁻¹ * n₁` for all three conclusions. The root association
   `rootAssociation I I' (n₂⁻¹ * n₁)` is `rootAssociation_mul` applied to the
   association for `n₁` and to `rootAssociation_inv` of the association for
   `n₂`. Both laws hold because the class map to the normalizer modulo the
   centralizer and `weylCharacterAction` are group homomorphisms. The Levi
   witness is `conjugationMembership_mul n₁ n₂⁻¹ hn₁
   (conjugationMembership_inv n₂ hn₂)`. The isomorphism
   `σ' ≅ (conjugationFunctor (n₂⁻¹ * n₁) hn).obj σ` is
   `conjugationDataIsoTrans` applied to `e₁` and to `conjugationDataIsoSymm`
   of `e₂` (module `ConjugationComposition`).
   [Conjugation composition](ConjugationComposition.md)

The generic theorem needs no induction realization of `τ`. It also does not
use the nonvanishing of `r_J π`.

## Transitive dependencies

The account below follows the constants referenced in the types and values of
all declarations reachable from `rationalCuspidalSupportAssociation`. This
includes the closed proof of the extraction theorem. The list for the
extraction theorem, in particular its Bruhat–Tits, Tits-index and local
arithmetic inputs, is in its own Markdown.
[Extraction ledger](RationalCuspidalJacquetFactorProof.md)

### Geometric lemma (Renard VI.5.1)

The geometric lemma enters only through the extraction theorem.
`rationalCuspidalExtractionInputs_of_specialVertexInputs` uses
`exists_pointInducedJacquetGeometricFiltration`. For every smooth `σ`, this
gives a finite filtration of `r_J (i_I σ)` whose grades are isomorphic to the
`geometricTermFunctor` images of `σ` at minimal double-coset
representatives. Its proof goes through
`pointInducedJacquetGeometricFiltration_of_leviWeyl`,
`pointGeometricObjectFiltrationOfEpsilonBalance`,
`jacquetSupportGeometricTermIso`, `Langlands.Aubert.General.jacquetSupportOrbitIso`
and `inductionSupportOrbitIso`. These reach
`Langlands.Geometric.closedSubgroupMackeyFiltration`, the natural Mackey
support filtration (Bernstein–Zelevinsky 1977, 5.2). Its hypotheses are two
closed subgroups `P` and `Q` of a nonarchimedean locally compact Hausdorff
sigma-compact group `G` and a supplied finite ordering
`s : OrderedDoubleCosets P Q n` of the `(P, Q)`-double cosets, in which the
initial unions of orbits are open. For this ordering it identifies each grade
of the support filtration of compact induction from `P` restricted to `Q`,
as a functor on smooth complex representations of `P`, with the orbit-piece
functor `orbitPiece P Q w` at the orbit representative `w`: restriction along
the conjugation map `q ↦ w⁻¹ q w` from `Q ∩ w P w⁻¹` to `P`, followed by
compact induction to `Q`. There is no admissibility or length condition on the
representations. In the rational application `P` is the inducing standard
parabolic subgroup and `Q` the standard parabolic subgroup of the Jacquet
module. The ordering is supplied by `pointMinimalOrbitOrderingIdentityLast`,
reached through `pointGeometricObjectFiltrationOfEpsilonBalance`, which
orders the minimal double-coset representatives. The proof of the Mackey
filtration uses `Langlands.Geometric.closedOrbitSectionExtension`.
[Filtration](RationalInducedJacquetGeometricFiltration.md)
[Mackey filtration](../../Geometric/ClosedSubgroupMackeyProof.md)
[Orbit sections](../../Geometric/OrbitSectionExtensionProof.md)

### Adjointness

Only first adjointness is used, and only inside the extraction theorem.
`Langlands.Aubert.General.FirstAdjointness.equiv` identifies intertwiners
from a smooth representation of the ambient group into a normalized
induction with intertwiners from the normalized Jacquet module. It applies
to a semidirect decomposition with closed unimodular radical in a locally
compact nonarchimedean group. Its maps are built from
`Langlands.Jacquet.CharacterReciprocity.evaluation` and its
`evaluation_translate` lemma. It is reached through
`pointLeviStandardInductionCuspidalExclusion_of_specialVertexInputs` and
`Langlands.Aubert.General.hom_eq_zero_of_isCuspidalFor_of_induction`. That
exclusion shows that an induction from a proper standard Levi inside
`levi i ν J` has no irreducible `IsLeviCuspidal` subquotient. No second
adjointness theorem is used: no reached declaration or module has a name
containing `SecondAdjoint`.
[First adjointness](FirstAdjointness.md)
[Reciprocity evaluation](../../Jacquet/ReciprocityProof.md)

### Exactness

`jacquetFunctor_map_isShortExact` (module `AlternatingOperator`) is the
published `Jacquet.Localization.characterLocalizationExactness` applied with
a compact-limit unipotent subgroup. Its two direct uses are
`jacquet_subsingleton_of_isSubquotient` and
`standardJacquetFunctor_map_isShortExact_of_standardCocharacterStatement`.
The first enters step 2 through `IsLeviCuspidal.of_isSubquotient`. The second
enters the extraction theorem through
`rationalCuspidalJacquetFactorExtractionStatement_iff_induced`. At these two
calls the compact-limit property is proved from the displayed `hStandard` by
`standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement`.
In step 2 it is restricted to the Levi by
`isLimitOfCompactSubgroups_subgroupOf`. So it is not a premise.
[Localization exactness](../../Jacquet/LocalizationExactnessProof.md)

### Classification

No classification of smooth representations of the reductive group is used.
No module of `Langlands.Representation.LanglandsClassification` or
`Langlands.Representation.Character` is reached. No reached declaration has a
name containing `Tempered`, `LanglandsQuotient`, `LanglandsClassification` or
`Zelevinsky`. Of the modules of `Langlands.Representation.Aubert` outside the
folder `General`, exactly two generic ones are reached, and neither contains a
classification. No other module there is reached, in particular none of the
`GL`-specific multisegment theory.

* `Langlands.Representation.Aubert.GeneralCorollaryTargets`, for the predicate
  `Langlands.Aubert.General.IsCorollaryLeviCuspidal`: every proper standard
  normalized Jacquet module inside an actual closed Levi is a zero object. It
  is a hypothesis of the proper-source vanishing condition
  `PointCuspidalGeometricTermVanishing`, which the extraction theorem uses
  through `inducedCuspidalJacquetFactorExtraction_of_filtration_exclusion`.
  The predicate is converted to `IsLeviCuspidal` by
  `isCorollaryLeviCuspidal_iff_isLeviCuspidal`. Its two reached users are
  `pointGeometricSourceJacquet_subsingleton_of_cuspidal` and
  `pointGeometricCuspidalGradeDichotomy_of_geometry_exclusion`.
* `Langlands.Representation.Aubert.SubgroupTransition`, for
  `Langlands.Aubert.SubgroupTransition.inducing`: the unnormalized quotient
  action of `P` on the trivial-character `U`-coinvariants. Its two direct
  users are `Langlands.Aubert.General.inducingRepresentation_jacquet_eq`
  (module `Parabolic`), whose type identifies it, for a closed unimodular
  radical, with the inducing representation of the normalized Jacquet module,
  and the first-adjointness
  lemma `Langlands.Aubert.General.FirstAdjointness.quotient_covariance`, which
  uses that equation.

The Bruhat–Tits branch behind the extraction theorem uses the following
rank-one, Cartan and highest-weight classifications:

* `Langlands.GroupScheme.localRankOneClassification` (local split-rank-one
  absolutely almost-simple simply connected groups). Its direct uses are
  `Langlands.GroupScheme.localKneserTits` and
  `Langlands.Geometry.Building.affineIwahoriTits`. One path to it goes
  through `Langlands.Geometry.Building.bruhatTitsAvailability`,
  `groupAxiomsExistence` and `rootValuationBuildingConstruction`.
* `Langlands.GroupScheme.localRankOneTitsIndex` (their Tits indices), used
  only by `localRankOneClassification`.
* `Langlands.GroupScheme.absolutelyAlmostSimpleCartanClassification` and
  `Langlands.LinearAlgebra.finiteCartanClassification` (the irreducible
  finite Cartan matrices). The second is used only by the first. The first
  is used by `localRankOneTitsIndex_or_E6_or_residual_of_componentFactor`,
  which is reached through `localRankOneTitsIndexReductionToE6D4` and
  `localRankOneTitsIndexReduction`.
* `Langlands.GroupScheme.splitHighestWeightClassification` (irreducible
  algebraic representations of split groups by highest weight). Its direct
  uses are the dominant Tits class and Tits obstruction lemmas of
  `GaloisPinningData` and two lemmas of `SplitPinning.HighestSubquotientData`.
  One path to it from `localRankOneTitsIndex` goes through
  `TitsIndexData.not_hasRankOneD4InnerOrNoFixedLeafIndex`.

The integral-model branch of the same construction also uses a
classification of fields. One path runs from
`Langlands.BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence`
through `Langlands.Geometry.Building.bruhatTitsAvailability`,
`groupAxiomsExistence`, `Langlands.Geometry.Building.integralModelAxioms`,
`Langlands.BruhatTits.IntegralModels.unramifiedModelKernel`,
`Langlands.GroupScheme.quasiSplitSteinbergQuotient`,
`Langlands.GroupScheme.ClassFunctions.stronglyRegularFibres` and
`Langlands.GroupScheme.Dynamic.exists_unipotent_conj_eq_mul` to the
Ax–Grothendieck theorems `Langlands.AlgebraicGeometry.axGrothendieck_points`,
`Langlands.Algebra.axGrothendieck_algHom` and Mathlib's
`ax_grothendieck_zeroLocus` and `ax_grothendieck_of_definable`. The last
uses Mathlib's `FirstOrder.Field.ACF_isComplete` and
`FirstOrder.Field.ACF_categorical`, which reach
`IsAlgClosed.ringEquiv_of_equiv_of_char_eq`: uncountable algebraically
closed fields of the same characteristic and cardinality are isomorphic.
The remaining structural classifications behind the extraction theorem are
listed in its ledger.
[Extraction ledger](RationalCuspidalJacquetFactorProof.md)

From `Langlands.Representation.Classification.SupercuspidalSupport` only the
generic smooth-representation lemmas `SmoothRep.isSubquotient_iff_exists`,
`SmoothRep.hom_hom_injective`, `SmoothRep.hom_hom_surjective` and
`SmoothRep.IsSubquotient.of_iso_right` are used.
[Rank-one classification](../../../GroupScheme/SimplyConnected/LocalRankOneClassificationProof.md)

### Character independence

No theorem on linear independence of characters of smooth representations
is reached. No reached declaration has a name containing
`CharacterIndependence`, and no reached module of `Langlands.Representation`
has a name containing `Independence`. The character-independence theorem that
is reached is Mathlib's `linearIndependent_monoidHom` (Dedekind). For a
source with `MulOneClass` and a codomain `L` that is a commutative ring with
`IsDomain`, the monoid homomorphisms into `L` are linearly independent over
`L` as functions. Its reached algebra-homomorphism users
`linearIndependent_algHom_toLinearMap` and `linearIndependent_toLinearMap`
keep this integral-domain codomain. Its thirteen
direct uses concern algebraic groups, Galois descent and field theory:

* Mathlib: `linearIndependent_algHom_toLinearMap`, `linearIndependent_toLinearMap`
  and `groupCohomology.Hilbert90.aux_ne_zero`;
* split tori and units: `Langlands.GroupScheme.splitTorus.eq_zero_of_evaluateUnits_eq_zero`,
  `Langlands.Geometry.Building.SplitTorusUnitDetection.eq_zero_of_evaluateUnits_eq_zero`
  and `Langlands.Algebra.HopfPointIntegralClosure.eq_zero_of_forall_evalUnits_eq_zero`;
* Galois descent: `Langlands.LinearAlgebra.GaloisFixedBasis.linearIndependent_automorphisms`,
  `Langlands.GroupScheme.GaloisRingCover.tensorHom_bijective`,
  `Langlands.GroupScheme.Descent.galoisFunctions_linearIndependent`,
  `Langlands.GroupScheme.exists_stabilizer_sum_ne_zero` and
  `Langlands.GroupScheme.TorusDensity.exists_lev_conjFamily_ne_zero`;
* norms and traces: `Langlands.BruhatTits.RationalPoints.CentralNormKernel.eq_zero_of_sum_mul_pow_eq_zero`
  and `Langlands.CyclicNorm.exists_weightedTrace_ne_zero`.

One path is: `BruhatTits.Iwasawa.availableIwasawa`,
`GroupScheme.parabolicDynamic`,
`ParabolicDynamicProof.exists_dynamicPresentation_of_isParabolicSubgroup`,
Mathlib's `Finite.algHom`, then `linearIndependent_algHom_toLinearMap`.

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French
edition dated 9 July 2026
(`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`),
Théorème VI.5.4, implication (iv) ⇒ (i). The statement is on printed p. 173
(PDF p. 179) and the proof on printed p. 174 (PDF p. 180). Renard's condition
(iv), a common Jordan–Hölder factor, becomes the actual irreducible
subquotient `π` of both inductions; no finite length is used. Condition (i),
`g M g⁻¹ = M'` with `ρ^g = ρ'`, becomes the representative `n` with `hn`,
`rootAssociation` and the isomorphism with `conjugationFunctor n hn`.

Renard attaches a cuspidal datum to `π` using Corollaire VI.2.1,
Proposition VI.5.3 (ii), (iii) and exactness of `r_Q`. He then compares the
datum with both inducing data. The Library route differs in one step: it
takes an irreducible `IsLeviCuspidal` subquotient of a nonzero Jacquet module
of minimal index, not an irreducible supercuspidal subrepresentation. It
then transports through the explicit product representative described above.
