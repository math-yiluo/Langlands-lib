# Finite length of the actual rational terminal cokernel

Module `Langlands.Representation.Aubert.General.RationalSharpFiniteLength`,
namespace `Langlands.Aubert.General.RationalPointFamily`.

The theorem `rationalSharpFiniteLength` proves exactly the published proposition
`RationalSharpFiniteLengthStatement.{u, v}`
([statement](RationalSharpConsequenceTargets.md)). It has no hypotheses, and its
level parameters are the statement's independent universes `u` and `v`. Its
axioms are `propext`, `Classical.choice` and `Quot.sound`.

```
theorem rationalSharpFiniteLength : RationalSharpFiniteLengthStatement.{u, v}
```

## What is proved

Fix the following data:

- a nonarchimedean local field `k : Type u` of any characteristic;
- a connected reductive group scheme `G` over `Spec k`;
- a maximal split torus `i : T.toGrp ⟶ G` and a generic cocharacter `ν`.

Give `G(k) = RationalPoint k G.X` the canonical evaluation topology
`pointTopology`, and assume that it is locally compact, nonarchimedean and
Hausdorff. The structural premises are exactly the ones the statement displays:

- `hStandard : StandardCocharacterStatement.{u}`;
- `hOrder : StandardParabolicOrderStatement.{u}`;
- `hRoots : HasRelativeRootSystem i`;
- closedness `hU` of every actual standard unipotent radical
  `unipotent i ν I`;
- `hUc`: every such radical is a limit of compact subgroups.

Enumerate `SimpleRoot i ν` by `simpleRelativeRootFintype` and fix any linear
order on it. Then the theorem proves
`SharpFiniteLengthTarget.{u, u, max (u + 1) v}` on the literal standard families
`parabolic i ν`, `levi i ν` and `unipotent i ν`. Explicitly: for every
`I : Finset (SimpleRoot i ν)` and every smooth complex representation `E` of
`G(k)` with carrier in `Type (max (u + 1) v)` that has finite length, the actual
terminal cokernel `StandardComplex.sharpObject … E I` has finite length. This is
the cokernel of the incoming differential at degree `|S| - |I|` of the actual
normalized complex whose terms are the composites `i_J r_J E`.

`E` is not assumed to lie in a support category. The statement has no premise
`hInter`, `hM`, `hN` or `hZ`, no endpoint premise and no admissibility or
finite-length premise on the functors. Each case the statement includes is
covered:

- `G` split, quasi-split but not split, or not quasi-split;
- `k` of positive characteristic;
- `SimpleRoot i ν` empty (relative rank zero).

The proof is uniform in all of them.

## The Lean proof

The proof is the term

```
rationalSharpFiniteLengthStatement_of_dynamic
  dynamicInductionFiniteLength.{u, max (u + 1) v}
  dynamicJacquetFiniteLength.{u, max (u + 1) v}
```

It uses three published theorems.

1. **Renard VI.6.2.** `Langlands.Aubert.General.dynamicInductionFiniteLength`
   (module `DynamicInductionFiniteLength`, [page](DynamicInductionFiniteLength.md))
   proves `DynamicInductionFiniteLengthStatement.{u, uV}` without hypotheses.
   For every nonarchimedean local field `F`, every connected reductive `G` over
   `F` and every cocharacter `χ`, the actual normalized induction functor of
   `P(χ)(F) = Z(χ)(F) ⋉ U(χ)(F)` preserves finite length. It is taken at
   `uV := max (u + 1) v`.
2. **Renard VI.6.4.** `Langlands.Aubert.General.dynamicJacquetFiniteLength`
   (module `DynamicJacquetFiniteLengthProof`,
   [page](DynamicJacquetFiniteLengthProof.md)) proves
   `DynamicJacquetFiniteLengthStatement.{u, uV}` without hypotheses: the
   actual normalized Jacquet functor of the same decomposition preserves finite
   length. It is taken at the same `uV`.
3. **Reduction.**
   `Langlands.Aubert.General.RationalPointFamily.rationalSharpFiniteLengthStatement_of_dynamic`
   (module `RationalSharpFiniteLengthProof`, [page](RationalSharpFiniteLengthProof.md))
   proves `RationalSharpFiniteLengthStatement.{u, v}` from the two dynamic
   statements at carrier universe `max (u + 1) v`. It introduces every binder
   of the target as displayed and then combines two published results:
   - `standardInductionJacquet_preservesFiniteLength_of_dynamic`
     (module `RationalStandardFiniteLength`). For each `J` it chooses, by
     `hStandard`, a standard cocharacter `χ` whose dynamic parabolic,
     centralizer and unipotent subgroups have as rational points exactly
     `parabolic i ν J`, `levi i ν J` and `unipotent i ν J`. It applies the
     two dynamic statements to `χ` and transports the result along these
     equalities. Then it composes the two functors into the actual
     `inductionJacquetFunctor`. The topology `pointTopology` of the target is
     by definition `rationalPointTopology k G.X`, the topology of the
     dynamic statements, so the adapter needs no topology comparison.
   - `sharpFiniteLengthTarget_of_inductionJacquet` (module
     `SharpFiniteLength`). Each homogeneous degree of the complex embeds
     equivariantly in the finite product of its terms `i_J r_J E`, so it has
     finite length. The terminal cokernel is a quotient of its degree, so it
     has finite length too. Exactness of the complex is not used.

The universes match. Inside the reduction the adapter asks for each dynamic
statement at carrier universe `max u (max (u + 1) v)`. Lean identifies this
level with `max (u + 1) v` by level normalization, so the two theorems above,
taken at `max (u + 1) v`, are accepted as they are.

The proof adds no hypothesis to the target. The statement's binders enter as
follows:

- `hStandard` and `hU` give the decompositions
  `isSemidirectDecomposition_of_standardCocharacterStatement` and the closed
  radicals of the target, and they are passed to the adapter;
- `hOrder` enters only through the monotonicity proofs
  `standardParabolic_monotone` and `standardUnipotent_antitone` that the
  target fixes;
- `hUc` enters only through `standardUnipotent_isUnimodular`;
- `hRoots` enters only through the enumeration `simpleRelativeRootFintype`.

Finite length of the terms `i_J r_J E` is proved, not assumed.

## Transitive dependencies

The dependencies were checked at Library commit
`e85e36c7b9615ffc5c2bbf2c69bb6db093b34fd3` on 30 November 2026. The check was a
declaration traversal, not an import traversal. Starting from a root, it
repeatedly expanded each reached constant defined in a module under
`Langlands`, using `Lean.ConstantInfo.getUsedConstantsAsSet`, which covers
types and values. Constants from Lean and Mathlib were not expanded. Each
constant was placed in its defining module with `Environment.getModuleIdxFor?`.
The diagnostic compiled with no errors or warnings in the Library's Lean
environment. It is a development check, not a proof.

| Root | Project constants | Project modules | Constants in `Representation.Classification` modules |
| --- | ---: | ---: | ---: |
| `rationalSharpFiniteLength` | 95,612 | 7,705 | 10 |
| `rationalSharpFiniteLengthStatement_of_dynamic` | 1,045 | 78 | 0 |
| `dynamicInductionFiniteLength` | 94,729 | 7,604 | 6 |
| `dynamicJacquetFiniteLength` | 91,851 | 7,383 | 7 |

**Langlands classification.** No reached constant is in a module under
`Langlands.Representation.LanglandsClassification`, and no reached constant is in
the namespaces `Langlands.Classification` or `Langlands.LanglandsClassification`.
The ten constants in modules under `Langlands.Representation.Classification` are
generic lemmas about smooth representations of an arbitrary group. None of them
is a classification theorem, a GL result or a result on segments or
multisegments.

| Module | Constants |
| --- | --- |
| `Classification.SupercuspidalSupport` | `SmoothRep.isSubquotient_iff_exists` (with its generated `match_1_1`), `SmoothRep.IsSubrepresentation.isSubquotient`, `SmoothRep.IsQuotient.isSubquotient`, `SmoothRep.IsSubquotient.of_iso_right`, `SmoothRep.hom_hom_surjective`, `SmoothRep.hom_hom_injective` |
| `Classification.SupercuspidalContragredientAux` | `isIrreducible_iff_of_equiv` |
| `Classification.FiniteLengthProof` | `FiniteLengthAssembly.finiteLength_comp_surjective_iff`, `FiniteLengthAssembly.length_comp_surjective` |

All names in the table are in the namespace `Langlands`. In order, these
lemmas do the following:

- characterize a subquotient `B` of `A` by a smooth representation `C` with an
  injective intertwiner `C ⟶ A` and a surjective intertwiner `C ⟶ B`;
- include subrepresentations and quotients among subquotients;
- transport a subquotient along an isomorphism;
- show that the underlying map of an isomorphism is surjective, and that it is
  injective;
- show that a linear equivalence of representations preserves irreducibility;
- show that pulling back along a surjective homomorphism of the acting group
  keeps the module length, and hence finite length.

The last two reach the closure only through
`dynamicLevi_hasFiniteLength_of_admissible_finite` in the proof of
`dynamicJacquetFiniteLength`. `isIrreducible_iff_of_equiv` is reached through
`isIrreducible_universeLift_iff`. The subquotient lemmas are reached through
generic subquotient and filtration results: `smoothSubquotientTransitivity`,
`ExactFamilyLength.nontrivial_of_isSubquotient` and
`ObjectRepFiltration.exists_smoothGradedObject_subquotient`, among others.

**Character independence.** No reached constant is in a module under
`Langlands.Representation.Character`. No reached constant of a module under
`Langlands.Representation` contains `ndependen`, `Indep` or `indep` in its
name. Linear independence of the characters of smooth representations is
therefore not used.

Structural independence results for characters of monoids, algebras,
coalgebras and group schemes are used. Every result in this entry is reached
through both dynamic theorems and not through the reduction. The check listed
every reached constant whose name contains `inearIndep`, `ndependen`, `Indep`
or `indep`, together with its direct users in the closure. The results fall
into four groups.

*Dedekind–Artin independence (Mathlib).*

- `linearIndependent_monoidHom G L` (module
  `Mathlib.LinearAlgebra.LinearIndependent.Basic`). Let `G` be a `MulOneClass`
  and `L` a commutative ring that is a domain. Then the distinct monoid
  homomorphisms `G →* L` are `L`-linearly independent as functions `G → L`.
- `linearIndependent_toLinearMap R A B` (module `Mathlib.FieldTheory.Fixed`)
  and `linearIndependent_algHom_toLinearMap K M L` (module
  `Mathlib.LinearAlgebra.LinearIndependent.Lemmas`). Let `R` be a commutative
  semiring, `A` an `R`-algebra that is a semiring, and `B` a commutative
  `R`-algebra that is a domain. Then the distinct `R`-algebra homomorphisms
  `A →ₐ[R] B` are `B`-linearly independent as `R`-linear maps. The second
  lemma has the same hypotheses, with the variables named `K`, `M` and `L`.

The direct users of `linearIndependent_monoidHom` in the closure are the
following ten declarations. Each is given with its module, and all names are
under `Langlands`.

- `GroupScheme.splitTorus.eq_zero_of_evaluateUnits_eq_zero`
  (`GroupScheme.Rational.SplitTorusRationalDetection`);
- `Geometry.Building.SplitTorusUnitDetection.eq_zero_of_evaluateUnits_eq_zero`
  (`Geometry.Building.SplitTorusUnitDetection`);
- `GroupScheme.TorusDensity.exists_lev_conjFamily_ne_zero`
  (`GroupScheme.Torus.GaloisDensityAlgebra`);
- `GroupScheme.exists_stabilizer_sum_ne_zero`
  (`GroupScheme.Rational.MergedRootGaloisData`);
- `GroupScheme.GaloisRingCover.tensorHom_bijective`
  (`GroupScheme.IntegralGaloisCocycle`);
- `GroupScheme.Descent.galoisFunctions_linearIndependent`
  (`GroupScheme.Descent.FiniteGaloisTensor`);
- `LinearAlgebra.GaloisFixedBasis.linearIndependent_automorphisms`
  (`LinearAlgebra.GeneralLinearGaloisFixedBasis`);
- `Algebra.HopfPointIntegralClosure.eq_zero_of_forall_evalUnits_eq_zero`
  (`Algebra.HopfPointIntegralClosure`);
- `CyclicNorm.exists_weightedTrace_ne_zero` (`Algebra.CyclicNormCommutator`);
- `BruhatTits.RationalPoints.CentralNormKernel.eq_zero_of_sum_mul_pow_eq_zero`
  (`BruhatTits.RationalPoints.CentralNormKernel.ExponentialPolynomial`).

Two of them restate Dedekind's lemma for automorphisms. These are
`galoisFunctions_linearIndependent` and `linearIndependent_automorphisms`: for
fields `K` and `L` in one universe with `L` a `K`-algebra, the distinct
`K`-algebra automorphisms of `L` are `L`-linearly independent as functions
`L → L`.

The direct users of `linearIndependent_toLinearMap` are
`LinearAlgebra.GaloisVectorDescent.coeff_eq_zero_of_sum_eq_zero` (module
`LinearAlgebra.GaloisVectorDescent`) and `GaloisDescent.galMatrix_isUnit`
(module `Algebra.BrauerCorestriction.GaloisDescent`). The only direct user of
`linearIndependent_algHom_toLinearMap` is
`Langlands.Algebra.SeparableTensor.embeddingEvaluationStatement` (module
`Algebra.SeparableTensorProof`). It applies the lemma to fields `k`, `K` and
`Ω` and proves the following: if `K/k` is finite separable and every minimal
polynomial over `k` of an element of `K` splits over `Ω`, then the evaluation
map `Ω ⊗[k] K → ((K →ₐ[k] Ω) → Ω)` is bijective. Both dynamic theorems reach
it, for example through `Langlands.FieldTheory.finiteGaloisTensorDecomposition`.

*Group-like elements (Mathlib).* `linearIndepOn_isGroupLikeElem` and
`linearIndep_groupLikeVal` (module `Mathlib.RingTheory.Coalgebra.GroupLike`)
assume a commutative ring `R` that is a domain and an `R`-coalgebra `A` that is
torsion-free as an `R`-module. They state that the group-like elements of `A`
are `R`-linearly independent. The second states this for the family indexed
by the type `GroupLike R A`. Their direct users, with modules under
`Langlands`, are:

- for `linearIndepOn_isGroupLikeElem`:
  `Langlands.GroupLike.domainBaseChange_bijective`
  (`Algebra.GroupLikeDomainRigidity`), `Langlands.GroupLike.baseChange_bijective`
  (`Algebra.GroupLikeBaseChange`),
  `Langlands.GroupScheme.Diagonalizable.groupLike_mem_of_span_eq_top`
  (`GroupScheme.Torus.ClosedSubgroupPresentationProof`), and
  `Langlands.CoalgebraDescent.subcoalgebra_groupLike_spanning` and
  `Langlands.CoalgebraDescent.exists_finite_convolutionDualEquivPi`
  (`RingTheory.Coalgebra.SeparablyClosedGroupLikeSpanningProof`);
- for `linearIndep_groupLikeVal`: an auxiliary proof inside each of
  `Langlands.GroupScheme.Unipotent.groupLikeBasis`
  (`GroupScheme.Unipotent.SplitTorusSubgroupHom`) and
  `Langlands.GroupLike.basisOfSpan` (`Algebra.GroupLikeBaseChange`), and
  `Langlands.MonoidAlgebra.liftGroupLikeBialgHom_injective`
  (`Algebra.GroupLikeReconstruction`).

Both dynamic theorems reach both lemmas, for example through
`Langlands.GroupScheme.torusFiniteGaloisSplitting`, which
`Langlands.GroupScheme.dynamicCentralizerReductive` uses directly.

*Rational characters of group schemes (Library).* Two Library theorems are in
this group.

- `Langlands.GroupScheme.CharacterLattice.linearIndepOn_of_comul` (module
  `GroupScheme.Rational.CharacterLatticeAlgebra`). Let `k` be a field, `O` a
  `k`-vector space and `Δ : O →ₗ[k] O ⊗[k] O` a linear map. Then every set of
  nonzero elements `a` with `Δ a = a ⊗ₜ a` is `k`-linearly independent. Its
  proof repeats the argument of Mathlib's `linearIndepOn_isGroupLikeElem`. Its
  only direct user is the next theorem.
- `Langlands.GroupScheme.CharacterUnits.linearIndependent_unit` (module
  `GroupScheme.Rational.CharacterUnits`). Let `G` be an affine group scheme over
  a field `k`. Then the units of the coordinate algebra `O(G)` attached to
  distinct rational characters `G ⟶ 𝔾_m` are `k`-linearly independent.

The direct users of `linearIndependent_unit` are:

- `Langlands.GroupScheme.rationalCharacterLattice`
  (`GroupScheme.Rational.CharacterLatticeProof`);
- `Langlands.GroupScheme.CoordinateWeights.exists_characterCoefficient`
  (`GroupScheme.Rational.CoordinateCotangentIndependence`);
- `Langlands.GroupScheme.MatrixRepresentation.exists_characterCoefficient`
  (`GroupScheme.MatrixRepresentation.CharacterSpaces`);
- `Langlands.GroupScheme.SplitTorusQuotientFactor.coordMap_injective` and
  `Langlands.GroupScheme.SplitTorusQuotientFactor.free_finite`
  (`GroupScheme.Torus.SplitTorusQuotientFactor`).

Both dynamic theorems reach `linearIndependent_unit`, for example through
`rationalCharacterLattice`. That theorem shows that, for a connected
reductive `G` over a field, the rational characters form a free `ℤ`-module of
finite rank. It carries the independence of the units into the fraction
field of `O(G)` and then applies
`Langlands.GroupScheme.CharacterLattice.free_and_finite`. That
lemma and the lemmas of the same module it relies on take this independence
as a hypothesis: `finite_of_linearIndepOn`, `finite_quotient`,
`linearIndependent_out_field` and `linearIndependent_out_adjoin`.

*Weight spaces of distinct characters.* The following reached theorems state
that a family of weight spaces is independent (`iSupIndep`). Depending on the
theorem, the family is indexed by characters, by exponent vectors `I → ℤ` of a
split torus, or by eigenvalue functions.

- `Langlands.GroupScheme.MatrixRepresentation.characterSpace_iSupIndep`
  (`GroupScheme.MatrixRepresentation.CharacterSpaces`): for a matrix
  representation of an affine group scheme over a field, the character spaces
  of distinct rational characters. Its projectors come from
  `exists_characterCoefficient`, hence from `linearIndependent_unit`.
- `Langlands.GroupScheme.SplitPinning.iSupIndep_representationWeightSpace`
  (`GroupScheme.Rational.PathFundamentalWeights`): obtained from
  `characterSpace_iSupIndep` for the restricted representation
  `ρ.restrict p.inclusion`.
- `Langlands.GroupScheme.CoordinateWeights.cotangentWeightSpace_iSupIndep`
  (`GroupScheme.Rational.CoordinateCotangentIndependence`): the cotangent
  character eigenspaces of an action of a commutative affine group scheme on an
  affine group over a field.
- `Langlands.GroupScheme.RelativeRoot.iSupIndep_actionWeightSpace`
  (`GroupScheme.Rational.SemigroupWeightSupport`) and
  `Langlands.GroupScheme.RelativeRoot.HomogeneousVectorCoordinates.independent_weightSpaces`
  (`GroupScheme.Rational.VectorCoordinateLieSupport`): the weight spaces of an
  action by automorphisms of a split torus on a group scheme over a field.
- `Langlands.GroupScheme.PointedCoordinateWeights.tensorWeightSpace_iSupIndep`
  (`GroupScheme.Rational.CoordinateTensorSupport`): transported from an
  internal direct sum of product weight spaces, which is a hypothesis.
- `Langlands.GroupScheme.FiniteMatrixAlgebraTorusWeights.rowWeightSpace_iSupIndep`
  (`GroupScheme.Torus.FiniteMatrixRowWeights`): row weight spaces over a
  division ring.
- `Langlands.GroupScheme.GeneralLinear.CocharacterDiagonal.iSupIndep_weightColumns`
  (`GroupScheme.IntegralLinearEmbedding.Diagonalization`): weight columns of a
  matrix representation of a split torus over a ring.
- `Langlands.LieKolchin.iSupIndep_weightSpace`
  (`Group.LieKolchin.CommonEigenvector`): for a monoid homomorphism
  `A →* Module.End k V` over a field `k`, the simultaneous eigenspaces of
  distinct eigenvalue functions `A → k`.
- Mathlib's `Module.End.eigenspaces_iSupIndep` and
  `Module.End.independent_maxGenEigenspace`: the eigenspaces, and the
  maximal generalized eigenspaces, of one endomorphism for distinct
  eigenvalues.

No other reached constant whose name matches one of the four patterns
concerns independence of characters. The other matches fall into three kinds:

- generic lemmas on linear, affine and algebraic independence and on
  `iSupIndep`;
- independence statements for roots, coroots, vectors and field elements;
- uses of "independence" for independence of a choice, such as
  `Langlands.GroupScheme.titsIndexIndependence` and
  `Langlands.GroupScheme.StarActionIndependence.starActionIndependence`.

**Adjointness.** First adjointness is used only in the proof of
`dynamicInductionFiniteLength`. It enters there through the following
declarations:

- `Langlands.Aubert.General.FirstAdjointness.equiv` (module
  `Aubert.General.FirstAdjointness`): the bijection between intertwiners
  `A ⟶ i(σ)` and intertwiners `r(A) ⟶ σ` for the actual normalized functors of
  any semidirect decomposition `P = M ⋉ U` of a locally compact
  nonarchimedean group. It assumes that `U` is closed and that
  `IsUnimodularModulus U hU` holds, and nothing about finite length or
  admissibility.
- `Langlands.Jacquet.CharacterReciprocity.evaluation`, with its translation
  and covariance lemmas (module `Jacquet.ReciprocityProof`), which `equiv` is
  built from.

The proof of `dynamicInductionFiniteLength` uses `equiv` in two places:

- through `CuspidalEmbedding.adjointOfJacquetMap` in the cuspidal embedding
  `exists_cuspidal_embedding_in_levi` (Renard VI.2.1), used by
  `dynamicIrreducibleInductionFiniteLengthReduction`;
- through `hom_eq_zero_of_isCuspidalFor_of_induction` in the cuspidal exclusion
  used by `rationalSupercuspidalInductionFiniteLength` (Renard VI.5.4).

In both places the unimodularity input is proved: the proofs of both
`dynamicIrreducibleInductionFiniteLengthReduction` and
`rationalSupercuspidalInductionFiniteLength` reach
`isUnimodularModulus_of_isLimitOfCompactSubgroups`. The proofs of
`dynamicJacquetFiniteLength` and of the reduction reach no adjointness
constant. No reached constant of a module under `Langlands.Representation` is
named for second adjointness. Leaving out generated auxiliary constants, the
reached constants of modules under `Langlands.Representation` whose names
contain "adjoint", "Frobenius" or "Reciprocity" are the following:

- the constants of `FirstAdjointness` and `CharacterReciprocity` above;
- `CuspidalEmbedding.adjointOfJacquetMap` and its injectivity lemma;
- `GroupScheme.Dynamic.characterRestrict_centralizerAdjointDeterminant_eq_centralizing`
  and `GroupScheme.Dynamic.centralizerAdjointAction_restrict_eq_centralizingUnipotentAction`
  (module `CentralizingUnipotentHaarDeterminant`), which concern the adjoint
  action of the centralizer on the Lie algebra and are not adjunctions.

**Geometric lemma.** The geometric lemma (Renard VI.5.1) is used only in the
proof of `rationalSupercuspidalInductionFiniteLength` (Renard VI.5.4), inside
`dynamicInductionFiniteLength`. Unqualified names of Library declarations in
this entry are in the namespace `Langlands.Aubert.General.RationalPointFamily`;
names from other namespaces are written in full.

The proofs of `dynamicJacquetFiniteLength` and of the reduction reach no
constant of a module under `Langlands.Representation.Geometric`. Of the
declarations named in this entry, both reach only the definitions
`pointTopology`, `SimpleRoot`, `levi`, `unipotent`,
`Langlands.GroupScheme.StandardCocharacterStatement`,
`Langlands.GroupScheme.HasRelativeRootSystem` and
`Langlands.GroupScheme.simpleRelativeRootFintype`. The proof of
`dynamicJacquetFiniteLength` also reaches
`Langlands.GroupScheme.StandardLeviIntersectionStatement` and the structural
proofs `Langlands.GroupScheme.standardCocharacter`,
`Langlands.GroupScheme.standardLeviIntersection`,
`Langlands.GroupScheme.relativeRootSystem`,
`Langlands.BruhatTits.dynamicParabolicQuotientCompact` and
`Langlands.AlgebraicGeometry.PointTopology.rationalPoint_t2Space`. Neither
reaches the filtration theorem, the grade comparisons, the Jacquet detection
below, `rationalWeylComparison` or the standard-input reduction.

*The filtration theorem* is `exists_pointInducedJacquetGeometricFiltration`
(module `RationalInducedJacquetGeometricFiltration`). Its hypotheses are:

- a nonarchimedean local field `k`, a connected reductive `G` (`hG`), a maximal
  split torus `i` (`hi`) and a generic cocharacter `ν` (`hν`);
- the instances `LocallyCompactSpace`, `NonarchimedeanGroup` and `T2Space` on
  `G(k)`. Here the topology of `G(k)` is the module's local instance
  `rationalInducedJacquetGeometricFiltrationPointTopology`, which is defined
  as `pointTopology`. It only implements the topology of the target and is not
  part of the result;
- `hStandard : Langlands.GroupScheme.StandardCocharacterStatement` and
  `hInter : Langlands.GroupScheme.StandardLeviIntersectionStatement`, which
  give the actual standard semidirect decompositions and those of standard
  parabolics inside standard Levis;
- `hRoots : Langlands.GroupScheme.HasRelativeRootSystem i` and an enumeration
  `Fintype (SimpleRoot i ν)`;
- `hN : HasPointNormalizerComparison i` and
  `hZ : HasPointCentralizerComparison i`. These say that the rational points of
  the scheme normalizer and of the scheme centralizer of the torus are the
  normalizer and the centralizer in `G(k)` of the torus points;
- `hM` and `hU`: every standard Levi `levi i ν A` and every standard unipotent
  radical `unipotent i ν A` is closed.

From these data, `exists_rootSpanPointCoxeterSystem` constructs an actual
Coxeter matrix `C` and an actual Coxeter system `cs` on the relative Weyl group
of the torus points, together with the root-length comparison
`RootLengthComparison i ν hN hZ cs`. The filtration theorem returns this
system, the comparison, and `PointInducedJacquetGeometricFiltration` for `cs`,
proved by `pointInducedJacquetGeometricFiltration_of_leviWeyl`. That
proposition is objectwise. For all standard `I` and `J` and every smooth
representation `σ` of `levi i ν I`, the actual object `r_J i_I σ` has a finite
filtration from zero to the whole object. Each grade is isomorphic to the
actual geometric term
`Langlands.Aubert.General.geometricTermFunctor … J I n hs ht` applied to `σ`,
for a minimal representative `w` of a double coset, a normalizer lift `n` of `w`
and actual source and target decompositions `hs`, `ht`. The filtration is the
ordered support filtration `pointGeometricObjectFiltrationOfEpsilonBalance`,
whose modulus characters cancel by `geometricEpsilon_mul_eq_one`.

*How the induction branch supplies the hypotheses.* The theorem
`dynamicInductionFiniteLength` reaches
`rationalSupercuspidalInductionFiniteLength` through
`Langlands.Aubert.General.dynamicIrreducibleInductionFiniteLengthReduction`.
That reduction applies the standard-input reduction
`Langlands.Aubert.General.dynamicInductionIrreducibleFiniteLength_of_standard_inputs`
to the published proofs `Langlands.GroupScheme.standardCocharacter`,
`Langlands.GroupScheme.standardLeviIntersection`,
`Langlands.GroupScheme.relativeRootSystem` and
`Langlands.BruhatTits.dynamicParabolicQuotientCompact`. For a cocharacter `χ`
of `G`,
`Langlands.Aubert.General.dynamicIrreducibleInductionEmbedding_of_standard_inputs`
obtains from `Langlands.Aubert.General.dynamicStandardPresentation` a maximal
split torus `i`, a generic `ν` and an index `K`. The standard parabolic, Levi
and radical at `K` are the rational points of `P(χ)`, `Z(χ)` and `U(χ)`. The
proof gets `T2Space` from
`Langlands.AlgebraicGeometry.PointTopology.rationalPoint_t2Space`, closed
radicals from `standardUnipotent_isClosed_of_standardCocharacterStatement` and
closed Levis from `levi_isClosed`. The locally compact and nonarchimedean
instances are binders of the dynamic statement. With these data,
`standardIrreducibleInductionEmbedding` applies
`RationalSupercuspidalInductionFiniteLengthStatement` after the cuspidal
embedding.

That statement has no binders `hN` and `hZ`. In the proof of
`rationalSupercuspidalInductionFiniteLength`,
`rationalSupercuspidalInductionFiniteLengthFromInputs` takes both from the
published theorem `rationalWeylComparison`. That theorem proves them for every
connected reductive group over a nonarchimedean local field and every maximal
split torus. The enumeration of simple roots is
`Langlands.GroupScheme.simpleRelativeRootFintype`. Finally,
`rationalCuspidalExtractionInputs_of_specialVertexInputs` applies
`exists_pointInducedJacquetGeometricFiltration` to these data.

*Grade comparisons.* The filtration alone does not bound the grades. Two
further theorems are applied:

- `pointCuspidalExtractionGeometry_of_rootComparisons` (module
  `RationalCuspidalExtractionGeometry`). It uses the root-length comparison, the
  positive simple-reflection comparison that
  `positiveSimpleReflectionComparison_of_rootLength` derives from it, and
  `hStandard`, `hInter`, `hM` and `hU`. It proves
  `PointCuspidalExtractionGeometry`, which has four parts:
  - the source intersection identities at minimal representatives;
  - the actual intersection decompositions there;
  - proper-source vanishing: the actual geometric term of an inside-Levi
    cuspidal `σ` is zero when the source intersection is proper;
  - full-intersection conjugacy: when both intersections are full, the
    normalizer lift `n` associates `I` with `J`, and the geometric term is
    isomorphic to the actual conjugate of `σ` by `n`.

  These are the cases (i) and (iii) of Renard VI.5.3 on the actual
  filtration.
- `pointAssociatedCuspidal_hasFiniteLength_of_geometricGrades` (module
  `RationalSupercuspidalInductionExtractionInputsProof`). Its hypotheses are:
  - the geometry `PointCuspidalExtractionGeometry` for a Coxeter system `cs`;
  - standard `I` and `J` and a point `n` with
    `rootAssociation i ν hN hZ I J n`;
  - an irreducible, inside-Levi cuspidal representation `σ` of `levi i ν I`;
  - a smooth representation `A` of `levi i ν J` with a finite filtration `s`.
    Every grade of `s` is isomorphic to an actual geometric term
    `geometricTermFunctor … J I m hs ht` applied to `σ`, for a minimal
    representative `w` for `cs`, a normalizer lift `m` of `w` and actual
    decompositions `hs` and `ht`.

  Its conclusion is `A.HasFiniteLength`. Each grade of `s` has length at most
  one. At a proper source intersection the grade is zero. At a full one the
  target intersection is full too, by
  `intersectionSubset_inv_eq_of_rootAssociation`, so the grade is an
  irreducible conjugate of `σ`. A finite filtration whose grades have length
  at most one gives finite length. The theorem itself says nothing about
  `r_J i_I σ`.

  `rationalAssociatedCuspidalJacquetFiniteLength_of_extractionInputs` applies
  it with `A = r_J i_I σ`. It takes the filtration of `r_J i_I σ` and its grade
  isomorphisms from the filtration theorem, and the geometry from
  `pointCuspidalExtractionGeometry_of_rootComparisons`. It proves that
  `r_J i_I σ` has finite length for every root-associated pair `I`, `J` and
  every irreducible inside-Levi cuspidal `σ` of `levi i ν I`. Root association
  is a hypothesis of both theorems. The assembly below applies them only to
  indices `J` that are root-associated to `I`.

*Jacquet factor extraction.* The same filtration and geometry give the
extraction step of VI.5.4. The theorem
`pointCuspidalJacquetFactor_of_geometricFiltration` (module
`RationalCuspidalGeometricExtraction`) takes the geometry
`PointCuspidalExtractionGeometry` and the proper-target exclusion
`PointProperTargetGeometricTermExclusion`. It then fixes the following data:

- arbitrary standard `I` and `J`;
- an irreducible representation `σ` of `levi i ν I` that is cuspidal inside
  the Levi: it is `Langlands.Aubert.General.IsLeviCuspidal` for the
  decompositions of the standard parabolics of `levi i ν I` given by `hInter`;
- an irreducible representation `τ` of `levi i ν J` that is cuspidal inside
  the Levi in the same sense;
- a smooth representation `A` of `levi i ν J` with a finite filtration whose
  grades are isomorphic to geometric terms of `σ`, as in the filtration
  theorem, such that `τ` is a subquotient of `A`.

Its conclusion is the following. There is a point `n` of `G(k)` with
`x ∈ levi i ν J ↔ n⁻¹ * x * n ∈ levi i ν I` for all `x`, that is,
`n (levi i ν I) n⁻¹ = levi i ν J`. For this point,
`rootAssociation i ν hN hZ I J n` holds and
`τ ≅ (conjugationFunctor n hn).obj σ`, with
`Langlands.Aubert.General.conjugationFunctor`. The conjugate
`(conjugationFunctor n hn).obj σ` is the representation of `levi i ν J`
obtained by pulling `σ` back along the isomorphism
`levi i ν J → levi i ν I`, `x ↦ n⁻¹ x n`. It acts on the space of `σ` by
`x ↦ σ(n⁻¹ x n)`. Here `rootAssociation i ν hN hZ I J n` means that `n`
normalizes the torus points and that its Weyl class carries the roots of `I`
onto those of `J`. No finite-length hypothesis on `A` or its grades is used.

`inducedCuspidalJacquetFactorExtraction_of_filtration_exclusion` (module
`RationalCuspidalExtractionInputs`) applies this theorem with `A = r_J i_I σ`
and the filtration of the filtration theorem. It obtains the proper-target
exclusion from `pointProperTargetGeometricTermExclusion_of_standardInduction`,
which comes from the proper-standard induction exclusion
`pointLeviStandardInductionCuspidalExclusion_of_specialVertexInputs`. That
exclusion is Renard VI.5.2 inside each standard Levi. The result is
`RationalInducedCuspidalJacquetFactorExtractionStatement`, the statement
`Langlands.Aubert.General.InducedCuspidalJacquetFactorExtractionTarget` on the
standard families. Fix arbitrary standard `I` and `J` and an irreducible
inside-Levi cuspidal representation `σ` of `levi i ν I`. Then every
irreducible inside-Levi cuspidal subquotient `τ` of `r_J i_I σ` is isomorphic
to the conjugate of `σ` by a point `n` with `n (levi i ν I) n⁻¹ = levi i ν J`
and `rootAssociation i ν hN hZ I J n`.

*Extraction through an arbitrary subquotient.* The detection below uses a
stronger statement, `RationalCuspidalJacquetFactorExtractionStatement` (module
`RationalCuspidalJacquetFactorTarget`). Its content is
`Langlands.Aubert.General.CuspidalJacquetFactorExtractionTarget` on the
standard families. Fix standard `I` and `J`, an irreducible inside-Levi
cuspidal `σ` of `levi i ν I`, and any smooth subquotient `π` of `i_I σ`. The
representation `π` need not be irreducible or of finite length. Then every
irreducible inside-Levi cuspidal subquotient `τ` of `r_J π` satisfies the
same conclusion: `τ` is isomorphic to the conjugate of `σ` by a point `n` with
`n (levi i ν I) n⁻¹ = levi i ν J` and `rootAssociation i ν hN hZ I J n`.

`rationalCuspidalJacquetFactorExtraction_of_inputs` (module
`RationalCuspidalExtractionInputs`) proves this statement. It applies the
equivalence `rationalCuspidalJacquetFactorExtractionStatement_iff_induced`
(module `CuspidalJacquetFactorReduction`) from right to left and proves the
right side by `inducedCuspidalJacquetFactorExtraction_of_filtration_exclusion`.
The equivalence specializes the generic
`Langlands.Aubert.General.cuspidalJacquetFactorExtractionTarget_iff_induced`,
which assumes that every `r_J` is exact. On the standard families this
exactness is proved by
`standardJacquetFunctor_map_isShortExact_of_standardCocharacterStatement`, so
the equivalence adds no hypothesis. The step from `π` to `i_I σ` is
`Langlands.Aubert.General.isSubquotient_jacquet_induction_of_exact`:

- an exact functor carries subquotients to subquotients
  (`Langlands.ExactSmoothTransport.map_isSubquotient`), so `r_J π` is a
  subquotient of `r_J i_I σ`;
- subquotient transitivity (`Langlands.smoothSubquotientTransitivity`) then
  makes `τ` a subquotient of `r_J i_I σ`.

The whole-induction statement then applies to `τ`. In Renard, the proof of
VI.5.4 (printed pp. 173–174) argues the same way for an irreducible
subquotient `π₀` of `i_P ρ`, with `ρ` irreducible supercuspidal. Since `r_Q`
is exact, an irreducible supercuspidal subrepresentation `ρ₀` of `r_Q π₀` is a
subquotient of `r_Q i_P ρ` (printed p. 174). Proposition VI.5.3 (ii)–(iii)
(printed p. 173) then applies to it.

*Assembly of VI.5.4.* `rationalSupercuspidalInductionFiniteLength` is
`rationalSupercuspidalInductionFiniteLengthFromExtractionInputs` applied to the
inputs that `rationalCuspidalExtractionInputs_of_specialVertexInputs`
provides. That theorem supplies two statements to
`rationalSupercuspidalInductionFiniteLengthFromInputs`:

- detection, the statement
  `RationalSupportCategoryIrreducibleJacquetDetectionStatement`, from
  `rationalSupportCategoryIrreducibleJacquetDetection_of_cuspidalFactors`
  applied to `rationalCuspidalJacquetFactorExtraction_of_inputs`;
- finite length of `r_J i_I σ` for every root-associated pair, from
  `rationalAssociatedCuspidalJacquetFiniteLength_of_extractionInputs`.

*The support category.* Detection concerns Aubert's category `Alg({I})`
(erratum, printed p. 4687), formalized as
`Langlands.Aubert.General.IsInSupportCategory` at the index `I`. A smooth
representation `E` of `G(k)` is in `Alg({I})` when every irreducible
subquotient `π` of `E` is a subquotient of `i_J ((conjugationFunctor n hn).obj σ)`
for some data that may depend on `π`:

- a standard index `J`;
- a point `n` with `n (levi i ν I) n⁻¹ = levi i ν J` and
  `rootAssociation i ν hN hZ I J n`;
- an irreducible inside-Levi cuspidal representation `σ` of `levi i ν I`.

No inducing representation is fixed. As in Aubert, `Alg({I})` depends only on
`I`. Detection states the following. Let `π` be an irreducible representation
in `Alg({I})`. Then there are a standard `J` and a point `n` with
`rootAssociation i ν hN hZ I J n` and `n (levi i ν I) n⁻¹ = levi i ν J` such
that `r_J π` is nonzero. Root association and Levi conjugacy are both
conclusions.

*The detection witness.* The proof of detection builds the pair `(J, n)` with
`rationalAssociatedJacquetWitnessOfCuspidalFactors`. That construction
specializes `Langlands.Aubert.General.associatedJacquetWitnessOfCuspidalFactors`.
Fix an irreducible `π` in `Alg({I})`.

1. By `exists_irreducible_cuspidal_jacquet_subquotient`, some standard `J`
   has `r_J π` nonzero, with an irreducible inside-Levi cuspidal subquotient
   `τ` of `r_J π`. This is the use of Renard's Corollaire VI.2.1 in the proof
   of VI.5.4 (printed p. 174).
2. The membership of `π` in `Alg({I})`, applied to `π` itself, gives a
   standard `K`, a point `n` with `n (levi i ν I) n⁻¹ = levi i ν K` and
   `rootAssociation i ν hN hZ I K n`, and an irreducible inside-Levi cuspidal
   `σ` of `levi i ν I`. With `σₙ = (conjugationFunctor n hn).obj σ`, the
   representation `π` is a subquotient of `i_K σₙ`.
3. The conjugate `σₙ` is irreducible. It is cuspidal inside `levi i ν K` by
   `isLeviCuspidal_conjugation`. The extraction through an arbitrary
   subquotient, applied to `K`, `J`, `σₙ`, `π` and `τ`, gives a point `m` with
   `m (levi i ν K) m⁻¹ = levi i ν J` and `rootAssociation i ν hN hZ K J m`.
4. The witness is `(J, m * n)`. `rootAssociation_mul` composes the two
   associations to `rootAssociation i ν hN hZ I J (m * n)`. The two Levi
   conjugacies compose to `(m n) (levi i ν I) (m n)⁻¹ = levi i ν J`.

*The length bound.* `rationalSupercuspidalInductionFiniteLengthFromInputs`
fixes an irreducible inside-Levi cuspidal `σ` of `levi i ν I`. It works with
the lift `σ' = SmoothRep.universeLift σ` to the carrier universe of the two
inputs. The lift is again irreducible, by
`Langlands.SmoothRep.isIrreducible_universeLift_iff`, and cuspidal inside the
Levi. The proof forms the finite type of indices `J` that are root-associated
to `I`, with the Jacquet functors `r_J`. These functors are exact by
`Langlands.Aubert.General.jacquetFunctor_map_isShortExact` and the compact-limit
property of the standard radicals.

`Langlands.Aubert.General.isInSupportCategory_cuspidalInduction` puts
`i_I σ'` in `Alg({I})`. Its inducing datum is `σ'`, with the identity point
and the association `rootAssociation_one`. By
`Langlands.Aubert.General.IsInSupportCategory.of_isSubquotient`, every
irreducible subquotient of `i_I σ'` is in `Alg({I})` too, so detection applies
to it. `Langlands.exactFamilyLengthBound` then bounds the composition length
of `i_I σ'` by the sum over these `J` of the lengths of `r_J i_I σ'`. This sum
is the function `l′` of Renard's proof of VI.5.4. Hence `i_I σ'` has finite
length. The last step,
`Langlands.Aubert.General.normalizedInduction_universeLift_hasFiniteLength_iff`,
transports finite length from `i_I σ'` to `i_I σ`. Both are the actual
normalized induction, of `σ'` and of `σ`.

The closure of `exists_pointInducedJacquetGeometricFiltration` alone reaches
242 constants of twenty modules under `Langlands.Representation.Geometric`.
These are all the constants of those modules reached from
`rationalSharpFiniteLength`. The modules are:

- coset orbits: `CosetAction`, `CosetOrbitOrdering`, `CosetOrbitHomeomorph`,
  `OrbitRepresentatives`, `ClosedOrbitLast`;
- the closed-subgroup Mackey filtration: `ClosedSubgroupDefinitions`,
  `ClosedSubgroupStatement`, `ClosedSubgroupOrbitOrdering`,
  `ClosedSubgroupMackeyProof`, `ClosedSubgroupAssembly`;
- support filtrations and orbit restriction: `SmoothSupportFiltration`,
  `OrbitRestriction`, `CompactOrbitRestriction`, `CompactSmoothComparison`,
  `OrbitSectionExtensionStatement`, `OrbitSectionExtensionProof`;
- intersections and Weyl data: `GeneralIntersections`,
  `GeneralIntersectionNormalizers`, `GeneralCorrectionCharacters`,
  `WeylDefinitions`.

All module names in this list are under `Langlands.Representation.Geometric`.

## Sources

The statement is the finite-length input needed for Aubert, *Dualité dans le
groupe de Grothendieck de la catégorie des représentations lisses de longueur
finie d'un groupe réductif p-adique*, Trans. Amer. Math. Soc. 347 (1995),
Corollaire 3.9 (a), printed p. 2189 (source id `aubert-1995-duality`). The proof
does not use Aubert's Proposition 3.2. The support category `Alg({I})` is
defined in Aubert's erratum to that paper, Trans. Amer. Math. Soc. 348 (1996),
4687–4690, printed p. 4687 (source id `aubert-1996-duality-erratum`).

The two dynamic theorems formalize David Renard, *Représentations des groupes
réductifs p-adiques*, French version dated 9 July 2026 (source id
`renard-2026-representations-groupes-reductifs-padiques`):

- VI.6.2, "Induction et longueur finie", printed p. 178 (PDF p. 184);
- VI.6.4, printed p. 179 (PDF p. 185).

The Library's induction functor uses the positive half Haar modulus and its
Jacquet functor the inverse half. These are reciprocal to Renard's modular
convention, and every functor in the proof is the Library's actual normalized
functor.
