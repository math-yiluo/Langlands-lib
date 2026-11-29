# Rational rank-one length two: proof

Module `Langlands.Representation.Aubert.General.RationalRankOneLengthTwoProof`,
namespace `Langlands.Aubert.General.RationalPointFamily`.

The type of the theorem `rationalRankOneLengthTwo` is the whole proposition
`Langlands.Aubert.General.RationalPointFamily.RationalRankOneLengthTwoStatement.{u, v}`
of the module `Langlands.Representation.Aubert.General.RationalCorollaryTargets`.
The universes `u` and `v` stay independent, and the theorem has no parameters
beyond that proposition. Its axioms are `propext`, `Classical.choice` and
`Quot.sound`.
[Statement](RationalCorollaryTargets.md)

## What is proved

The proposition quantifies over every field `k : Type u` with `ValuativeRel`,
`TopologicalSpace` and `IsNonarchimedeanLocalField`, positive characteristic
included. It also quantifies over every connected reductive group scheme `G`
over `Spec k`, nonsplit and non-quasi-split groups included. It uses an actual
maximal split torus `i` and the rational-point group `RationalPoint k G.X`
with the canonical evaluation topology `pointTopology`. It has explicit
`LocallyCompactSpace`, `NonarchimedeanGroup` and `T2Space` premises for that
topology. It keeps a generic cocharacter `ν` and the premises
`StandardCocharacterStatement`, `StandardLeviIntersectionStatement`,
`HasRelativeRootSystem i`, and closedness `hU` of every actual standard
unipotent radical and `hM` of every actual standard Levi.

For these data the conclusion is the generic `rankOneLengthTwo` on the actual
families `parabolic i ν`, `levi i ν` and `unipotent i ν`, indexed by the
literal `SimpleRoot i ν`, with carriers in `Type (max (u + 1) v)`. The ambient
decompositions come from `isSemidirectDecomposition_of_standardCocharacterStatement`
and the restricted inside-Levi decompositions from
`isSemidirectDecomposition_in_levi`. Let `J = Finset.univ.erase α` and let `σ`
be a finite-length irreducible smooth complex representation of `levi i ν J`.
Assume `σ` satisfies `IsCorollaryLeviCuspidal`: every proper standard
normalized Jacquet module inside `levi i ν J` is a zero object. Assume also
that the actual normalized induction `i_J σ` is not irreducible. Then there
are finite-length representations `ρplus` and `ρminus` of the rational points
with `HasTwoConstituents (i_J σ) ρplus ρminus`. Both are irreducible, and
they sit in an actual short exact sequence with `i_J σ` in the middle, in one
of the two orders. No splitting or semisimplicity is asserted. When the
simple-root type is empty there is no maximal `J`, and the statement holds
vacuously.

## Proof

The Lean term is one application.

```
rationalRankOneLengthTwo_of_extraction.{u, v}
  rationalCuspidalJacquetFactorExtraction.{u, v}
```

- `rationalRankOneLengthTwo_of_extraction` (module
  `Langlands.Representation.Aubert.General.RationalRankOneLengthTwoReduction`)
  proves `RationalCuspidalJacquetFactorExtractionStatement.{u, v} →
  RationalRankOneLengthTwoStatement.{u, v}`.
  [Reduction](RationalRankOneLengthTwoReduction.md)
- `rationalCuspidalJacquetFactorExtraction` (module
  `Langlands.Representation.Aubert.General.RationalCuspidalJacquetFactorProof`)
  proves `RationalCuspidalJacquetFactorExtractionStatement.{u, v}` with no
  hypothesis. [Extraction](RationalCuspidalJacquetFactorProof.md)

The argument behind these two declarations runs as follows.

1. Extraction (Renard VI.5.3(ii),(iii)). Let `σ` be an irreducible
   inside-Levi cuspidal representation of `levi i ν I`, `π` any smooth
   subquotient of `i_I σ`, and `τ` an irreducible inside-Levi cuspidal
   subquotient of `r_J π`. Then there is a rational point `n` with
   `hn : ∀ x, x ∈ levi i ν J ↔ n⁻¹ * x * n ∈ levi i ν I`, satisfying the
   root association `rootAssociation i ν hN hZ I J n`, such that `τ` is
   isomorphic to `(conjugationFunctor n hn).obj σ`. That conjugate is the
   representation `x ↦ σ (n⁻¹ * x * n)` of `levi i ν J`: the map
   `x ↦ n⁻¹ * x * n` goes from the target Levi `levi i ν J` to the source
   Levi `levi i ν I`. Here `hN` and `hZ` are the point normalizer and
   centralizer comparisons, premises of the extraction statement that the
   reduction discharges by `rationalWeylComparison`.
   `rationalCuspidalJacquetFactorExtraction` applies
   `rationalCuspidalJacquetFactorExtraction_of_jointBasis` to
   `Langlands.BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence`.
   That theorem gives one special vertex with the special compact
   properties, the simultaneous standard basis and the Cartan comparison.
2. Detection. `rationalMaximalCuspidalJacquetDetectionFromExtraction`
   (module `RationalMaximalCuspidalDetectionProof`) turns extraction into
   `RationalMaximalCuspidalJacquetDetectionStatement.{u, v}`. Every actual
   irreducible subquotient `D` of `i_J σ` has a nonzero normalized Jacquet
   module at some coatom `univ.erase β`. The proof finds an irreducible
   cuspidal subquotient of a nonzero `r_I D`
   (`exists_irreducible_cuspidal_jacquet_subquotient`). Extraction makes `I` a
   root associate of `J`, and `rootAssociation_isMaximalStandard` makes `I`
   maximal. [Detection](RationalMaximalCuspidalDetectionProof.md)
3. Budget. `rationalMaximalCuspidalJacquetBudget` (module
   `RationalMaximalCuspidalJacquetBudgetProof`) proves that the composition
   lengths of the actual normalized Jacquet modules of `i_J σ` at all coatoms
   add up to at most two. [Budget](RationalMaximalCuspidalJacquetBudgetProof.md)
4. Length bound. `rationalRankOneLengthTwoFromInputs` (module
   `RationalRankOneLengthInputsProof`) combines detection and the budget
   through `exactFamilyLengthBound`. The family is the coatom Jacquet
   functors, exact by `jacquetFunctor_map_isShortExact` with compact-limit
   radicals from
   `standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement`.
   This gives `repLength (i_J σ) ≤ 2`. The induction is nonzero by
   `rationalStandardInductionNonzero`. Then
   `exists_hasTwoConstituents_of_length_le_two` turns the bound and
   reducibility into the two factors and the short exact sequence.
   [Length bound](RationalRankOneLengthInputsProof.md)

## Dependency ledger

The entries below follow the constants in the types and values of all
declarations reachable from `rationalRankOneLengthTwo`. Each declaration
named here is a proved theorem or a definition of the Library or Mathlib.
None is a hypothesis of the target.

The extraction proof `rationalCuspidalJacquetFactorExtraction` applies
`Langlands.BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence`
(the joint basis below). The traversal was also run with that theorem
removed. A declaration is said to be reached *without the joint basis* when
it stays reachable then, through the budget, detection or the extraction
argument itself. It is said to be reached *only through the joint basis*
otherwise. In a path written with arrows, `A → B` means that the value of
`A` uses `B` directly. Paths described with "through" name some of the
intermediate declarations only.

### Langlands classification and other classification theorems

No declaration of the modules `Langlands.Representation.LanglandsClassification`
is reached. The entries below are selected uses, not a complete list of the
classification theorems reached. The first two lists name every reached
theorem whose name contains `classification` or `Classification`, apart
from compiler-generated auxiliary lemmas, and a private helper whose module
name contains `Classification`. These theorems concern algebraic groups, root
data, algebraic representations and Coxeter combinatorics. The reached
definitions with such names are the statements and hypothesis bundles of
the listed theorems, such as `LocalRankOneClassificationStatement` and
`LocalRankOneClassificationStatements`, the construction
`centralStableVectorSubgroupOfClassification`, and the two comparison
properties discussed after the lists. The third list names classification
results for other structures that extraction reaches only through the
joint basis. The extraction page records the remaining uses along its
branches, with their declarations and scopes, in its sections on central
simple algebras and local arithmetic and on integral models.
[Extraction](RationalCuspidalJacquetFactorProof.md)

Reached without the joint basis:

- `Langlands.GroupScheme.RelativeRoot.commutativeVectorClassification`
  (module `Langlands.GroupScheme.Rational.CentralVectorQuotientProof`) is
  the pair of `commutativeUnipotentVectorCharZero` and
  `smoothCommutativePTorsionVector`. Let `k` be an algebraically closed
  field. If `k` has characteristic zero, an affine smooth connected
  commutative unipotent group scheme over `k` is a vector group. If `k` has
  characteristic `p`, an affine smooth connected commutative group scheme
  over `k` with `x ^ p = 1` for every point `x` on every scheme test is a
  vector group. Both cases enter
  `Langlands.GroupScheme.RelativeRoot.centralStableVectorSubgroup`, through
  `centralStableVectorSubgroup_of_vectorInputs` and
  `centralStableVectorSubgroup_of_classification`. The theorem
  `nonempty_centralStableVectorSubgroupData_of_classification` is reached
  with them, through `centralStableVectorSubgroupOfClassification`. The
  budget reaches the classification by
  the orbit ordering of its geometric filtration:
  `rationalMaximalCuspidalJacquetBudget` →
  `rationalMaximalSourceGeometricFiltration` →
  `pointGeometricObjectFiltrationOfEpsilonBalance` →
  `pointMinimalOrbitOrderingIdentityLast` →
  `Langlands.GroupScheme.standardParabolicPointsStatement_proof` →
  `standardParabolicPointsStatement_of_bruhat_and_rankOneFactorization` →
  `relativeTitsSystemStatement_of_bruhat_and_rankOneFactorization` →
  `RootGeneratedCentralizerStructuralPremises.dynamicRootOrderedProduct` →
  `RelativeRoot.dynamicRootOrderedProduct_of_rayDecomposition` →
  `RelativeRoot.hasOrderedSemigroupProducts_of_unipotent` →
  `RelativeRoot.unipotentSemigroupOrderedProduct` →
  `RelativeRoot.centralStableVectorSubgroup`. So the standard-parabolic
  point theorem builds the rational Tits system, and its ordered products of
  root subgroups use the vector-group classification. Extraction reaches the
  same theorem as well. The extraction page lists those uses, including the
  characteristic-zero case in `Langlands.GroupScheme.dynamicCentralizerReductive`.
  [Extraction](RationalCuspidalJacquetFactorProof.md)
- `Langlands.Group.RelativeWeylIndexing.coatom_simpleSurvivor_classification`
  (module `Langlands.Group.RelativeWeylCoatomSurvivors`) is a statement about
  a finite Coxeter system. Let `J = univ.erase b` be a coatom, `I` a subset
  with `I.card = J.card`, and `w` a minimal representative for `(I, J)` that
  maps the simple reflections of `J` to simple reflections of `I`. Then
  either `I = J` and `w = 1`, or `I` is the associated subset of `J` and `w`
  is the inverse of the longest representative. The budget uses it by
  `rationalMaximalCuspidalJacquetBudget` →
  `rationalMaximalCuspidalJacquetBudget_of_maximalSourceFiltration` →
  `pointCoatomJacquetBudget_of_geometricFiltrations` →
  `coatomFullSourceIndicatorBudget` →
  `card_fullIntersectionPairs_coatom_le_two` → `coatomSimpleSurvivorBound`
  → `simpleSurvivorPairs_coatom`. For the source `J` this bounds by two the
  number of pairs of an equal-rank target `I` and a minimal representative
  whose intersection with `J` is all of `J`.

Reached only through the joint basis, by
`Langlands.Geometry.Building.bruhatTitsAvailability` →
`Langlands.Geometry.Building.groupAxiomsExistence` →
`rootValuationBuildingConstruction` → `affineIwahoriTits`:

- `Langlands.GroupScheme.localRankOneClassification` is the classification
  of simply connected absolutely almost-simple groups of split rank one over
  a nonarchimedean local field. With it are reached
  `localRankOneClassification_of_indexStatements`,
  `localKneserTits_of_rankOneLeviFactors_of_classification` and
  `localAbsolutelyAlmostSimpleRankOneKneserTits_of_classification`.
- `Langlands.GroupScheme.absolutelyAlmostSimpleCartanClassification` and
  `Langlands.LinearAlgebra.finiteCartanClassification`, the classification of
  connected finite Cartan matrices, enter through `localRankOneTitsIndex`,
  `localRankOneTitsIndexReductionToE6D4` and
  `localRankOneTitsIndex_or_E6_or_residual_of_componentFactor`. With them
  are reached `FiniteCartanMatrix.classification_of_connected`,
  `classification_from_leaf`, `classification_from_leaf_numbering` and the
  leaf extension lemmas `leafExtension_A_classification`,
  `leafExtension_A_simple_classification` and
  `leafExtension_B_classification` to `leafExtension_D_classification`.
- `Langlands.GroupScheme.splitHighestWeightClassification` is the
  fundamental theorem of highest weight for a split pinning over an
  arbitrary field. It enters by `localRankOneTitsIndex` →
  `TitsIndexData.not_hasRankOneE6BranchIndex` →
  `TitsIndexData.AnisotropicKernelIndex.titsObstruction_eq` →
  `GaloisPinningData.LeviComparison.titsObstruction_comp_starFixedRestriction`
  → `titsObstructionValue_eq` → `titsObstructionValue_eq_of_isDominantWeight`.
  Its proof module also contributes the local instance
  `SplitPinning.splitHighestWeightClassificationProofInst1`, which records
  that the underlying scheme of the group is affine.
- The private helper `unramifiedAffineHom` of the module
  `Langlands.GroupScheme.IntegralModel.UnramifiedModelClassification` enters
  through `localSimplyConnectedCocycleVanishing` and the unramified twisted
  residue quotient.

Classification results for other structures, reached only through the joint
basis. Their paths start at declarations of the second list or at
`groupAxiomsExistence`:

- Mathlib's Artin–Wedderburn theorem
  `IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite`. Let `R₀` be a
  commutative semiring and `R` a simple Artinian `R₀`-algebra that is finite
  as an `R₀`-module. Then `R` is isomorphic as an `R₀`-algebra to the
  matrix algebra `Matrix (Fin n) (Fin n) D` for some `n ≠ 0` and some
  division algebra `D` over `R₀` that is finite as an `R₀`-module. With it
  are reached `IsSimpleRing.exists_algEquiv_matrix_end_mulOpposite`, the
  presentation by matrices over the opposite of the endomorphism algebra of
  a simple left ideal, and `IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed`,
  the full matrix algebra presentation over an algebraically closed base.
  One path is `affineIwahoriTits` →
  `Langlands.GroupScheme.Quaternionic.localSpinKneserTits` →
  `Langlands.GroupScheme.Quaternionic.SpinKernel.spinKernelGenerator` →
  `Langlands.CentralSimple.exists_matrix_chart` →
  `IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed` →
  `IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite` →
  `IsSimpleRing.exists_algEquiv_matrix_end_mulOpposite`. The branches of
  `localRankOneClassification` reach it as well, for example the inner-A
  branch through
  `Langlands.GroupScheme.CentralSimpleUnits.divisionMatrixPresentation`.
- Mathlib's `IsAlgClosed.ringEquiv_of_equiv_of_char_eq`. Two algebraically
  closed fields `K` and `L` of the same characteristic, with `K`
  uncountable and with a bijection `K ≃ L`, are isomorphic as rings. With
  it is reached its characteristic-zero case
  `IsAlgClosed.ringEquiv_of_equiv_of_charZero`. The integral-model branch
  reaches it by `Langlands.Geometry.Building.groupAxiomsExistence` →
  `Langlands.Geometry.Building.integralModelAxioms` →
  `Langlands.BruhatTits.IntegralModels.integralModelAxiomsStatement_of_unramified_remaining`
  → `Langlands.BruhatTits.IntegralModels.unramifiedModelKernel` →
  `Langlands.GroupScheme.quasiSplitSteinbergQuotient` →
  `quasiSplitSteinbergQuotient_of_rationalLifting` →
  `Langlands.GroupScheme.ClassFunctions.stronglyRegularFibres` →
  `Langlands.GroupScheme.Dynamic.exists_unipotent_conj_eq_mul` →
  `Langlands.AlgebraicGeometry.axGrothendieck_points` →
  `Langlands.Algebra.axGrothendieck_algHom` → `ax_grothendieck_zeroLocus` →
  `ax_grothendieck_of_definable` → `FirstOrder.Field.ACF_isComplete` →
  `FirstOrder.Field.ACF_categorical` →
  `IsAlgClosed.ringEquiv_of_equiv_of_char_eq`.
- Mathlib's `littleWedderburn`, which makes a finite division ring a field,
  is reached by `localAbsolutelyAlmostSimpleRankOneKneserTits_of_classification`
  →
  `Langlands.GroupScheme.CentralSimpleUnits.BinaryRoot.parabolicElementarySubgroup_eq_top_of_local_of_iso`
  → `Langlands.CentralDivision.localSK1` → `littleWedderburn`.
- The definition `Langlands.ClassFieldTheory.Local.localBrauerInvariant`,
  Serre's local invariant, is an additive isomorphism from the Brauer group
  of a nonarchimedean local field onto `ℚ/ℤ`. It is reached by
  `localRankOneClassification` → `localRankOneTitsIndex` →
  `TitsIndexData.not_hasRankOneD4InnerOrNoFixedLeafIndex` →
  `localBrauerInvariant`.

`Langlands.Plancherel.RenardCartan.HasSpecialCompactValuationClassification`
is reached through `rationalPositiveCartanCover`. Despite its name it is a
comparison property of dominant Cartan representatives modulo the
centralizer norm kernel, not a classification of representations.
`Langlands.Plancherel.RenardCartan.HasSameCompactLeviClassification` is
also reached. It is the analogous property for the compact intersection
with a standard Levi subgroup.

The module `Langlands.Representation.Classification.SupercuspidalSupport`
contributes only four elementary subquotient lemmas.

- `SmoothRep.isSubquotient_iff_exists` says that `B` is a subquotient of `A`
  exactly when some representation embeds in `A` and maps onto `B`.
- `SmoothRep.hom_hom_injective` and `SmoothRep.hom_hom_surjective` say that
  the underlying map of an isomorphism is injective and surjective.
- `SmoothRep.IsSubquotient.of_iso_right` transports a subquotient along an
  isomorphism of the ambient representation.

They are used by `smoothSubquotientTransitivity` inside
`exactFamilyLengthBound`, and by
`pointProperTargetGeometricTermExclusion_of_standardInduction`.

### Character independence

No linear independence of characters of smooth representations is used.
Mathlib's `linearIndependent_monoidHom` (Dedekind's lemma) is used. For a
type `G` with `MulOneClass G` and a commutative ring `L` that is a domain, it
says that the monoid homomorphisms `G →* L`, as functions `G → L`, are
linearly independent over `L`. Thirteen declarations of the closure apply it
directly. In each of them the homomorphisms are monomials on a group of
unit tuples, field automorphisms, algebra homomorphisms or powers of one
element. None of them concerns representations of the rational points.

Direct uses reached without the joint basis:

1. `Langlands.GroupScheme.splitTorus.eq_zero_of_evaluateUnits_eq_zero`
   (module `Langlands.GroupScheme.Rational.SplitTorusRationalDetection`).
   Let `k` be an infinite field and `I` a finite index type. A Laurent
   polynomial in `AddMonoidAlgebra k (I → ℤ)` that vanishes at every
   rational unit tuple `I → kˣ` is zero. Detection reaches it by `rationalWeylComparison` →
   `Langlands.GroupScheme.normalizerPointsInfiniteField` →
   `IsSplitTorus.exists_factor_of_kpoints` →
   `IsSplitTorus.rationalPointsDetectFunctions` →
   `splitTorus.rationalPointsDetectFunctions` →
   `splitTorus.rationalPointsDetectFunctions_diagonalizable`. So the
   rational points of a split torus over an infinite field detect its
   regular functions.
2. `Langlands.GroupScheme.TorusDensity.exists_lev_conjFamily_ne_zero`
   (module `Langlands.GroupScheme.Torus.GaloisDensityAlgebra`). Let `k` be
   an infinite field, `K/k` a finite separable extension
   (`FiniteDimensional k K` and `Algebra.IsSeparable k K`) and `I` a finite
   index type. Consider a nonzero Laurent polynomial with coefficients in
   `K`, an element of `AddMonoidAlgebra K ((K ≃ₐ[k] K) × I →₀ ℤ)`. Its
   variables are `t_(σ,i)` and its exponents are finitely supported integer
   vectors. It does not vanish at all the Galois-conjugate unit tuples
   `t_(σ,i) = σ (s_i)` with `s : I → Kˣ`. The budget reaches it
   by `pointGeometricObjectFiltrationOfEpsilonBalance` →
   `jacquetSupportGeometricTermIso` →
   `Langlands.BruhatTits.dynamicParabolicQuotientCompact` →
   `dynamicFlagQuotientExistence` → `reductiveRationalPointDensity` →
   `reductiveRationalPointDensity_of_domination` →
   `reductiveRationalPointDensity_of_domination_of_splitting` →
   `TorusDensity.dense_rationalPoints_of_isSplitTorus_baseChange` →
   `TorusDensity.exists_lev_normFamily_ne_zero`. The density theorem
   `TorusDensity.dense_rationalPoints_of_isSplitTorus_baseChange` (module
   `Langlands.GroupScheme.Torus.RationalDensity`) takes an infinite field
   `k`, a finite Galois extension `K/k` (`FiniteDimensional k K` and
   `IsGalois k K`) and a group scheme `T` over `k` whose base change to `K`
   is a split torus. It says that the rational points of `T` are Zariski
   dense. Its proof applies `TorusDensity.exists_lev_normFamily_ne_zero`
   (module `Langlands.GroupScheme.Torus.GaloisDensityAlgebra`) in the
   Laurent chart of the split base change. That theorem takes an infinite
   field `k`, a finite separable extension `K/k`, a finite index type `I`
   and a family `u` of units `u σ i` of `AddMonoidAlgebra K (I →₀ ℤ)`,
   indexed by `σ : K ≃ₐ[k] K` and `i : I`, with the identity-coordinate
   hypothesis `u 1 i = coord K i` for every `i`. Here `coord K i` is the
   coordinate unit `t_i`. For `t : I → Kˣ`, the norm-shaped point
   `normFamily u t` has coordinates `∏_σ σ (u σ i (t))`, where `u σ i (t)`
   is the value of `u σ i` at `t`. The theorem says that a nonzero element
   of `AddMonoidAlgebra K (I →₀ ℤ)` does not vanish at all these points.
   The identity-coordinate hypothesis is essential. For `k = K = ℚ`, one
   index and every `u σ i = 1`, every norm-shaped point is `1`, and the
   nonzero Laurent polynomial `t - 1` vanishes there. In the density theorem
   the family is `galUnit Λ`, the images of the coordinate units under the
   Galois twists of the Laurent chart `Λ`, and `galUnit_one` (module
   `Langlands.GroupScheme.Torus.RationalDensity`) supplies the hypothesis.
   The proof of `exists_lev_normFamily_ne_zero` uses the hypothesis to show
   that the substitution `t_i ↦ ∏_σ twist_σ (u σ i)` is injective
   (`normSubst_injective`). It then applies `exists_lev_conjFamily_ne_zero`
   to the image.
3. `Langlands.GroupScheme.Descent.galoisFunctions_linearIndependent`
   (module `Langlands.GroupScheme.Descent.FiniteGaloisTensor`). Distinct
   field automorphisms `L ≃ₐ[k] L` are linearly independent over `L` as
   functions. The extraction argument reaches it outside the joint basis by
   `pointLeviStandardInductionCuspidalExclusion_of_specialVertexInputs` →
   `Langlands.GroupScheme.dynamicCentralizerReductive` →
   `chevalleyUnipotentEnvelope` → `unipotentTorusBorelsToAllBorels` →
   `flagInvariantAffineOpenCover` → `maximalTorusConjugacy` →
   `solvableMaximalTorusConjugacy` →
   `solvableMaximalTorusConjugacy_of_torusQuotient` →
   `unipotentSplitTorusDomination` →
   `unipotentSplitTorusDomination_of_primeExponent` →
   `RelativeRoot.IsUnipotent.isSplitUnipotent_of_commutative_charZero` →
   `RelativeRoot.exists_central_split_subgroup_of_commutative_charZero` →
   `PolynomialPoint.exists_normOfCentralHom_tangent_ne_zero` →
   `PolynomialPoint.exists_galois_smul_sum_ne_zero`. The joint basis also
   reaches it, through `localRankOneClassification` and
   `innerTypeANormOne`.
4. Mathlib's `linearIndependent_algHom_toLinearMap`. The algebra
   homomorphisms `M →ₐ[K] L` into a domain `L` are linearly independent over
   `L` as linear maps. It gives the finiteness instance `Finite.algHom`. The
   budget reaches that instance by `rationalMaximalSourceGeometricFiltration`
   → `geometricEpsilon_mul_eq_one` → `characterRestrict_torusFactor_injective`
   → `Langlands.GroupScheme.centralSplitTorusCharacter` →
   `centralSplitTorusCharacter_of_centralTorusCharacter` →
   `CocharacterDetection.exists_gm_characterRestrict_ne_zero_of_isTorus` →
   `CocharacterDatum.IsDatum.exists_of_isSeparable`, whose value uses the
   instance `instFiniteAlgHomOfFinite` built from `Finite.algHom`. The
   budget also reaches
   `Langlands.Algebra.SeparableTensor.embeddingEvaluationStatement`, which
   applies item 4, through `WeilGm.separableEmbeddingIso`.
5. Mathlib's `linearIndependent_toLinearMap` (module
   `Mathlib.FieldTheory.Fixed`), the same independence for algebra
   homomorphisms. It gives `finrank_algHom` and Artin's
   `FixedPoints.finrank_eq_card`. The budget reaches these in the density
   argument of item 2, through `TorusDensity.exists_rationalPoint_of_fixed`
   (for a finite Galois extension `K/k`, a `K`-point of a `k`-scheme fixed
   by all of `Gal(K/k)` comes from a rational point),
   `IsGalois.fixedField_fixingSubgroup` and
   `IntermediateField.finrank_fixedField_eq_card`. Through the joint basis
   item 5 is also applied in
   `Langlands.LinearAlgebra.GaloisVectorDescent.coeff_eq_zero_of_sum_eq_zero`
   and `Langlands.GaloisDescent.galMatrix_isUnit`.

Direct uses reached only through the joint basis:

6. `Langlands.Geometry.Building.SplitTorusUnitDetection.eq_zero_of_evaluateUnits_eq_zero`.
   Let `v` be a valuation on a field `k`, with values in a linearly ordered
   commutative group with zero, whose valuation ring has an infinite residue
   field, and let `I` be a finite index type. A Laurent polynomial in
   `AddMonoidAlgebra k (I → ℤ)` that vanishes at every tuple `I → kˣ` of
   units of valuation one is zero. It is the bounded
   split-torus function detection of the integral-model argument:
   `groupAxiomsExistence` → `integralModelAxioms` →
   `integralModelAxiomsStatement_of_unramified_remaining` →
   `unramifiedFacetCommonTorus` → `unramifiedDescendedApartmentTorus` →
   `commute_of_kernelPointwiseCommute` → `hom_ext_characterValuationKernel`
   → `characterKernelDetectsFunctions_of_isSplitTorus` →
   `SplitTorusUnitDetection.characterKernelDetectsFunctions_split`.
7. `Langlands.Algebra.HopfPointIntegralClosure.eq_zero_of_forall_evalUnits_eq_zero`.
   Let `k` be an infinite field and `I` a finite index type. A Laurent
   polynomial in `AddMonoidAlgebra k (I → ℤ)` that vanishes at every unit
   tuple `I → kˣ` is zero. It enters through `unramifiedTorusClause` and
   `IntegralModel.SplitTorusClosure.exists_genericTorusMap_eq`.
8. `Langlands.GroupScheme.exists_stabilizer_sum_ne_zero` (module
   `Langlands.GroupScheme.Rational.MergedRootGaloisData`), for the
   automorphisms `K ≃ₐ[k] K` of a finite extension. It enters through
   `unramifiedModelKernel`, `quasiSplitSteinbergQuotient`,
   `ClassFunctions.stronglyRegularRationalLifting` and `evenChainGaloisData`.
9. `Langlands.GroupScheme.GaloisRingCover.tensorHom_bijective` (module
   `Langlands.GroupScheme.IntegralGaloisCocycle`). For a local finite free
   `R`-algebra `B` with a group `Γ` of order the rank of `B` acting
   faithfully on the residue field, `x ⊗ y ↦ (g ↦ x * g y)` is an
   isomorphism `B ⊗[R] B ≃ (Γ → B)`. It enters through
   `unramifiedApartmentDescent` and `unramifiedZeroJumpGaloisDescent`.
10. `Langlands.BruhatTits.RationalPoints.CentralNormKernel.eq_zero_of_sum_mul_pow_eq_zero`,
    the Vandermonde independence of the characters `n ↦ ν i ^ n` of
    `Multiplicative ℕ` for distinct `ν i`. It enters through
    `rootValuationBuildingConstruction` and `centralNormKernelCompactness`.
11. `Langlands.CyclicNorm.exists_weightedTrace_ne_zero` (module
    `Langlands.Algebra.CyclicNormCommutator`), for the powers of an
    automorphism of finite order. It enters through `affineIwahoriTits` and
    `Langlands.CentralDivision.localSK1`.
12. `Langlands.LinearAlgebra.GaloisFixedBasis.linearIndependent_automorphisms`,
    for the automorphisms `L ≃ₐ[K] L`. It enters through
    `localRankOneTitsIndex` and `typeG2CayleyPresentation`.
13. Mathlib's `groupCohomology.Hilbert90.aux_ne_zero`, for Hilbert's
    Theorem 90. It enters through `unramifiedParahoricModel`,
    `unramifiedTorusNeutralSurjectivityAssembly` and
    `Langlands.ClassFieldTheory.Local.finiteRelativeH1Vanishing`.

Two further independence results are reached without the joint basis.
Neither applies `linearIndependent_monoidHom` directly.

- `Langlands.GroupScheme.CharacterUnits.linearIndependent_unit` (module
  `Langlands.GroupScheme.Rational.CharacterUnits`). Let `G` be an affine
  group scheme over a field `k`. The units of the coordinate algebra
  `O(G)` attached to distinct rational characters `G ⟶ 𝔾_m` are
  `k`-linearly independent. The proof uses that these units are group-like
  for the comultiplication.
- `Langlands.GroupScheme.CharacterLattice.linearIndependent_out_field`
  (module `Langlands.GroupScheme.Rational.CharacterLatticeAlgebra`). Let
  `L/k` be a field extension, `M` an additive commutative group and
  `w : Multiplicative M →* L` a multiplicative map whose values are
  `k`-linearly independent. For every subgroup `P` of `M`, the values of
  `w` at representatives of the distinct cosets of `P` are linearly
  independent over the subfield of `L` generated over `k` by `w(P)`.

Their application here is the factorization of homomorphisms into split
tori, `Langlands.GroupScheme.IsSplitTorus.exists_fppfQuotient_factor`
(module `Langlands.GroupScheme.Torus.SplitTorusQuotientFactor`). A
homomorphism from a smooth connected affine group over a field into a split
torus factors as an fppf quotient map onto a split torus, with the same
kernel, followed by a closed immersion. Its proof uses
`SplitTorusQuotientFactor.free_finite`: every subgroup of the rational
characters of a smooth connected affine group over a field is a free
`ℤ`-module of finite rank. The factorization applies it to the subgroup
spanned by the coordinate characters of the homomorphism. The proof of
`free_finite` applies `linearIndependent_unit`, and reaches
`linearIndependent_out_field` through `CharacterLattice.free_and_finite`
and `CharacterLattice.finite_quotient`. The budget reaches the
factorization by `rationalMaximalSourceGeometricFiltration` →
`geometricEpsilon_mul_eq_one` → `characterRestrict_torusFactor_injective`
→ `Langlands.GroupScheme.centralSplitTorusCharacter` →
`reductiveCentralTorusSurjectivity` →
`reductiveCentralTorusSemisimpleQuotient` →
`algClosedReductiveNormalSolvableTorus` → `solvableTorusQuotient` →
`solvableTorusQuotient_of_kernel_prerequisites` →
`IsSolvableGroupScheme.triangularTorusQuotient`.

### Geometric lemma

- `exists_pointInducedJacquetGeometricFiltration` (module
  `RationalInducedJacquetGeometricFiltration`) is used by extraction. It
  gives a finite filtration of `r_J (i_I σ)` for every smooth `σ`, with
  grades isomorphic to the geometric terms of `σ` at the minimal double-coset
  representatives. [Filtration](RationalInducedJacquetGeometricFiltration.md)
- `rationalMaximalSourceGeometricFiltration` (module
  `RationalRankOneGeometricJacquetProof`) is used by the budget, with source a
  maximal standard Levi. [Budget filtration](RationalRankOneGeometricJacquetProof.md)

Both are proved for the actual standard families on the rational points of
every connected reductive group over every nonarchimedean local field.

### Adjointness

Only first (Frobenius) adjointness is used: `Langlands.Aubert.General.FirstAdjointness.equiv`.
It identifies intertwiners from `A` into the normalized induction of `ρ`
with intertwiners from the normalized Jacquet module of `A` to `ρ`. Its
scope is a semidirect decomposition with closed unimodular radical in a
locally compact nonarchimedean group. It is reached through
`hom_eq_zero_of_isCuspidalFor_of_induction`, inside
`pointLeviStandardInductionCuspidalExclusion_of_specialVertexInputs`: an
induction from a proper standard Levi inside a standard Levi has no
inside-Levi cuspidal irreducible subquotient.
[First adjointness](FirstAdjointness.md)
No declaration whose name refers to second adjointness is reached.

### Cuspidal support

The proof uses the existence of cuspidal support in Jacquet form. Both
results below are stated for the actual standard families of the target, on
the rational points of every connected reductive group over every
nonarchimedean local field. They need no finite-length or admissibility
premise on `π`.

- `Langlands.Aubert.General.RationalPointFamily.exists_nontrivial_isLeviCuspidal_jacquet`
  (module `RationalMinimalJacquet`). Let `π` be a nonzero smooth complex
  representation of the rational points. Then some standard subset `I` has
  a nonzero normalized Jacquet module `r_I π` that is `IsLeviCuspidal`:
  every proper standard Jacquet module of `r_I π` inside `levi i ν I` is a
  zero object. The proof takes `I` of minimal cardinality with `r_I π`
  nonzero. Such an `I` exists because the radical of the full standard
  subset is trivial, so `r_univ π` is nonzero. For a proper `K`, the
  inner Jacquet module of `r_I π` vanishes because the ambient Jacquet
  module at the smaller standard subset `leviIndex I K` vanishes. The
  comparison uses the product decomposition `unipotent_product_of_subset`
  of the radicals and
  `CuspidalEmbedding.subsingleton_jacquet_of_forall_mem_relations`,
  `CuspidalEmbedding.mem_relations_of_subsingleton` and
  `CuspidalEmbedding.closedNormalizerCharacter_eq_one_of_compactLimit`
  (module `RationalCuspidalEmbeddingProof`). The last one says that the
  normalizing character is trivial on a radical that is a limit of compact
  subgroups.
- `Langlands.Aubert.General.RationalPointFamily.exists_irreducible_cuspidal_jacquet_subquotient`
  (module `RationalCuspidalJacquetSubquotient`). For the same `π` there are
  a standard subset `I` with `r_I π` nonzero and an irreducible smooth
  representation `σ` of `levi i ν I`. This `σ` is `IsLeviCuspidal` and is an
  actual subquotient (`SmoothRep.IsSubquotient`) of `r_I π`. The proof
  applies the previous result. It then takes an irreducible subquotient by
  `SmoothRep.exists_isIrreducible_isSubquotient_of_nontrivial`, the quotient
  of the cyclic subrepresentation of a nonzero vector by a maximal proper
  subrepresentation. Cuspidality passes to that subquotient by
  `IsLeviCuspidal.of_isSubquotient`, with the compact-limit radicals inside
  the Levi. Detection applies this theorem to each irreducible subquotient
  `D` of `i_J σ` (step 2 above).

These results give the existence of a cuspidal datum for a nonzero smooth
representation, in Jacquet form. They assert no uniqueness up to
association. In this proof the identification of the cuspidal factor up to
conjugation comes from extraction, through the geometric lemma.
Whole-category splitting and the support defined through embeddings into
parabolic induction (Bernstein's cuspidal support) are not used.
`Langlands.CuspidalSupport.RationalWholeCuspidalCategoryDecompositionStatement`,
`rationalRankOneLengthTwo_of_wholeStatement` and the declarations of the
module `RationalLeviInductionExclusionFromWhole` are not reached. The
modules under `Langlands.Representation.CuspidalSupport` contribute only
the helper results listed at the end of this section.

Extraction shows that an induction from a proper standard Levi inside a
standard Levi has no inside-Levi cuspidal irreducible subquotient
(`pointLeviStandardInductionCuspidalExclusion_of_specialVertexInputs`).
That argument restricts to an open normal subgroup, through
`not_isSubquotient_of_compactRestriction`: a nonzero representation whose
compact restriction has compactly supported coefficients is not a
subquotient of a representation that receives no nonzero map from such
objects. It uses
`compactRestrictionSubrepresentation_ne_bot_of_isSubquotient`, which
reaches projectivity by `Langlands.CompactCoefficient.allProjectiveLift` →
`Langlands.CompactCoefficient.projective_of_compactCoefficients` →
`Langlands.CompactCoefficient.projective_of_hasCompactSmoothDualCoefficients`.
The last one is stated for a Hausdorff, locally compact, totally
disconnected topological group `G`. It says that an irreducible smooth
complex representation of `G` whose smooth-dual matrix coefficients have
compact support is projective in the category of smooth complex
representations of `G`. The middle one, for the same groups, extends this
to every smooth complex representation with compactly supported
smooth-dual coefficients. Its proof shows that such a representation is
semisimple and applies the irreducible case to its irreducible
subrepresentations. The proof of the irreducible case,
`projective_of_hasCompactSmoothDualCoefficients`, uses the following
lemmas of the modules
`Langlands.Cohomology.SupercuspidalExtCharZero.CoefficientMap` and
`Langlands.Cohomology.SupercuspidalExtCharZero.Positivity`.

- `exists_coefficientMap_bijective`: such an irreducible representation has
  a bijective coefficient map `V → V` at a compact open subgroup.
- `exists_coefficientMap_ne_zero`: a smooth representation with compactly
  supported coefficients and a nonzero vector has a nonzero coefficient map
  at a compact open subgroup. `exists_ne_zero_of_isIrreducible` gives the
  nonzero vector of an irreducible representation.
- `exists_cosetSum_ne_zero` (characteristic zero) and
  `exists_cosetSum_ne_zero_complex` (over `ℂ`) are positivity lemmas: a
  compactly supported function `F`, invariant on both sides under an open
  subgroup `U`, with `F 1 ≠ 0` has a nonzero sum over the cosets of `U` of
  products of its translates.

These are statements about compactly supported coefficients. They are not
cuspidal-support theorems.

The helper results from the modules under
`Langlands.Representation.CuspidalSupport` are the following.

- `QuasicuspidalEmbedding.exists_isCoatom_subrepresentation` gives a maximal
  proper subrepresentation of a nonzero representation generated by a finite
  set. `QuasicuspidalEmbedding.isIrreducible_of_isCoatom` makes the quotient
  by it irreducible. They are used through
  `SmoothRep.exists_isIrreducible_isSubquotient_of_nontrivial` in
  `exists_irreducible_cuspidal_jacquet_subquotient`.
- `JacquetDetectingFamilyLengthProof.lower` is part of the length bound
  `exactFamilyLengthBound`.
- `HarishChandra.averageMap_apply_mem` and
  `HarishChandra.exists_eq_zero_of_eventually_dual` are averaging lemmas.
  They are used in `Jacquet.mem_relations_of_compactCoefficients_of_iwahoriContraction`,
  inside `rationalCompactRestrictionCuspidal`.
- `openSubgroup_compactOpenCofinal` and `isSmoothVector_restrict_open_iff`
  are topological lemmas used in compact restriction.
  `Jacquet.coinvariantsMapEquiv` transports coinvariants in the geometric
  terms of the budget filtration. `isIrreducible_comp_of_surjective` keeps
  irreducibility under pullback along a surjective group homomorphism. It is
  used for the full-source geometric terms of the budget.
- `RationalSpecialVertexCompactInputsStatement` and
  `rationalSpecialVertexCompactInputs_of_jointBasis` package the
  special-vertex inputs of extraction from the joint basis.
- `GroupScheme.SplitTorusValuation.tendsto_uniformizerUnit_pow_zero` is used
  in the simultaneous standard basis.

### Grothendieck groups and composition series

`FiniteLengthGrothendieckGroup` is not used. From its module only the
definitions `SmoothRep.IsShortExact` and `SmoothRep.FiniteLengthObject` are
reached. Mathlib's `Algebra.GrothendieckAddGroup` appears only through
`AffineAddMonoid.dim` in `Langlands.GroupScheme.TorusConjugation.exists_regular`,
in the integral-model branch. `SmoothRep.IrreducibleGrothendieckProof.gradedSmooth`
(module `Langlands.Representation.Filtration.SmoothGradedObject`) is the
graded-object construction for filtrations. Mathlib's
`CompositionSeries.jordan_holder` is reached through
`Module.length_compositionSeries`, in
`SmoothRep.exists_two_irreducible_factors_of_length_le_two`, for the module
length of a representation.

### Aubert's Proposition 3.2

The route goes through detection, extraction and the geometric-lemma budget
described above. No declaration whose name refers to Aubert's Proposition 3.2
is reached.

## Source

The target is the length-two step in the proof of Corollary 1.10(b) of
A.-M. Aubert, *Dualité dans le groupe de Grothendieck de la catégorie des
représentations lisses de longueur finie d'un groupe réductif p-adique*,
Trans. Amer. Math. Soc. 347 (1995), 2179–2189 (`aubert-1995-duality`),
printed p. 2183. That step cites W. Casselman, *Introduction to the theory
of admissible representations of p-adic reductive groups*, draft of
1 May 1995 (`casselman-1995-admissible-representations`), §7.1,
Corollary 7.1.2 and Theorem 7.1.4, printed pp. 67–68. The target pair
records the derived general-reductive formulation. The Lean proof follows the
route described above, through Renard's Proposition VI.5.3 and the geometric
lemma VI.5.1, not Casselman's argument. The cited modules record its source
correspondences.
