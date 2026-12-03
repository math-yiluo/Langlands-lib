# Cuspidal-series retention by the terminal cokernel on rational points

Module `Langlands.Representation.Aubert.General.RationalSharpCuspidalSeriesProof`,
namespace `Langlands.Aubert.General.RationalPointFamily`.

```lean
theorem rationalSharpCuspidalSeries :
    RationalSharpCuspidalSeriesStatement.{u, v}
```

The theorem proves the full unapplied proposition
`Langlands.Aubert.General.RationalPointFamily.RationalSharpCuspidalSeriesStatement.{u, v}`
at independent universes `u` and `v`. [Statement](RationalSharpConsequenceTargets.md)

## Scope

The field `k : Type u` carries `Field`, `ValuativeRel`, `TopologicalSpace`
and `IsNonarchimedeanLocalField`. The group is `RationalPoint k G.X` with
`pointTopology`, where `G` is a connected reductive group scheme over `Spec k`,
`i : T.toGrp ⟶ G` is a maximal split torus and `ν` is a generic cocharacter.
This includes positive characteristic, nonsplit and non-quasi-split groups,
and relative rank zero with its empty simple-root set. The topology has
instances `LocallyCompactSpace`, `NonarchimedeanGroup` and `T2Space`.

The structural premises are `hStandard : StandardCocharacterStatement.{u}`,
`hOrder : StandardParabolicOrderStatement.{u}`,
`hInter : StandardLeviIntersectionStatement.{u}`,
`hRoots : HasRelativeRootSystem i`, and the point normalizer and centralizer
comparisons `hN` and `hZ`. The premises `hU` and `hM` give closedness of the
standard unipotent radicals and Levis. The premise `hUc` says that each
standard unipotent radical is a limit of compact subgroups. The proposition
quantifies over the linear order on `SimpleRoot i ν`, with finite enumeration
`simpleRelativeRootFintype i hRoots hi.isSplitSubtorus.1 ν`.

The conclusion instantiates `SharpCuspidalSeriesTarget.{u, u, max (u + 1) v}`
with the families `parabolic i ν`, `levi i ν` and `unipotent i ν`. Given a
finite set `I` of simple roots and a smooth complex representation `E` in the
cuspidal series of `levi i ν I`, it supplies a finite set `I'` and an actual
point `n` satisfying `rootAssociation i ν hN hZ I I' n` and
`x ∈ levi i ν I' ↔ n⁻¹ * x * n ∈ levi i ν I` for every point `x`.
The terminal cokernel `StandardComplex.sharpObject … E I` at degree
`|S| - |I|` belongs to the cuspidal series of `levi i ν I'`. Both
representations have carriers in `Type (max (u + 1) v)`. [Generic target](SharpConsequenceStatements.md)

## The proof

```lean
rationalSharpCuspidalSeriesReduction.{u, v}
  rationalSharpSupportRetention.{u, v}
  rationalSharpIrreducible.{u, v}
```

All three declarations are in `Langlands.Aubert.General.RationalPointFamily`.
The first applies the implication from support retention and irreducibility to
cuspidal-series retention. Its two arguments prove the entire original input
propositions at `.{u, v}`. [Reduction](RationalSharpCuspidalSeriesReduction.md) ·
[Support retention](RationalSharpSupportRetentionProof.md) ·
[Irreducibility](RationalSharpIrreducibleProof.md)

`rationalSharpCuspidalSeries_of_supportRetention_of_irreducible` specializes
`Langlands.Aubert.General.sharpCuspidalSeries_of_irreducible_supportRetention`
to the rational-point families, using the local instances of the statement.
[Generic reduction](SharpCuspidalSeriesReduction.md)

1. The input `E` belongs to `Alg({I})` by
   `IsInCuspidalSeries.isInSupportCategory`, using `rootAssociation_one` to
   associate `I` to itself by the identity point.
   [Support category](SupportCategory.md) · [Identity association](RootAssociationLaws.md)
2. The two inputs give irreducibility of `E#` and membership of `E#` in
   `Alg({I})`. Applying the support predicate to the irreducible subquotient
   `E#` itself (`Langlands.SmoothRep.isSubquotient_self`) gives a set `I'`,
   an association point `n`, the required Levi membership equivalence `hn`,
   and an irreducible inside-Levi cuspidal `σ` of `L_I`. The support witness
   presents `E#` as a subquotient of actual normalized induction
   from `L_{I'}` of `(conjugationFunctor n hn).obj σ`.
3. `associationCuspidalTransport_of_isLeviCuspidal` makes the conjugate a
   cuspidal-series witness on `L_{I'}`. Its irreducibility follows from
   `Langlands.isIrreducible_comp_continuousMulEquiv_iff` for
   `conjugationEquiv n hn`. The proper inside-Levi Jacquet modules vanish by
   `isLeviCuspidal_conjugation`. That theorem pairs the corresponding nested
   Levis and radicals and uses `GroupTransport.jacquetIsoApp` to transport
   subsingletonness of the actual normalized Jacquet quotients.
   [Conjugation invariance](RationalSupportAssociationInvariance.md)

## Support retention and irreducibility

`rationalSharpSupportRetention_of_inductionJacquet` uses
`rationalSupportCategoryInductionJacquet` to put every factor `i_K r_K E` of
the terminal degree in `Alg({I})`, for every smooth `E` in `Alg({I})`. The
jointly injective projections show that each irreducible subquotient of the
degree object is a subquotient of a factor. Then
`IsInSupportCategory.of_isQuotient` applies to the surjective terminal
projection and gives `E# ∈ Alg({I})`.
[Support retention proof](RationalSharpSupportRetentionProof.md)

`rationalSharpIrreducibleStatement_of_inputs` uses the actual finite-length
preservation theorems `dynamicInductionFiniteLength` and
`dynamicJacquetFiniteLength` at `.{u, max (u + 1) v}`. Its induction
compatibility proof is
`rationalInductionCompatibility_of_expansion_and_inducedWeyl` applied to
`rationalGeometricK0Expansion` and `rationalInducedK0WeylConjugacy`. The same
compatibility gives K₀ involutivity through
`rationalInvolutivityStatement_of_inductionCompatibility`.
`rationalSharpClassFormulaReduction` uses `rationalCorrectedGradedVanishing`,
`rationalSupportCategoryInductionJacquet`,
`rationalSupportCategoryExactnessDetection` and
`rationalSupportCategoryJacquetVanishing` to give the signed class of the
cokernel on `Alg({I})`. The signed operator preserves the class of induction
from an irreducible Levi-cuspidal object and sends the class of each
irreducible subquotient to the class of a nonzero cokernel. Additivity and the
length bounds on the complementary subquotients force the cokernel of `E`
to have length one. [Irreducibility proof](RationalSharpIrreducibleProof.md)

## Transitive dependencies

### Geometric lemma

The support, finite-length and corrected exactness proofs use
`exists_pointInducedJacquetGeometricFiltration` and
`pointInducedJacquetGeometricFiltration_of_leviWeyl` on the actual standard
rational-point families. They give a finite filtration of `r_J i_I σ` for
arbitrary smooth `σ` at the minimal Weyl double-coset representatives.
`inductionSupportOrbitIso` uses `Langlands.Geometric.closedSubgroupMackeyFiltration`
to compare orbit pieces, and `jacquetSupportGeometricTermIso` identifies
their normalized Jacquet grades. The corrected transitions use
`rationalCorrectedGradedTransitionStatement` and
`CorrectedFiltration.stepGradedMap` to compare actual maps on the surviving
minimal two-sided cells. `rationalGeometricK0Expansion` uses
`geometricK0Expansion_of_points_of_balance` to pass from the support filtration
and normalization balance to the sum of geometric terms on the whole exact
K₀ group of finite-length representations.
[Full smooth filtration](RationalInducedJacquetGeometricFiltration.md) ·
[Graded transitions](RationalCorrectedGradedTransitionProof.md) ·
[Exact K₀ expansion](RationalGeometricK0Expansion.md)

The Weyl comparison uses `RepresentedParabolic.representedGeometricLemma`
for arbitrary represented rational parabolic pairs with the displayed Levi
and radical data. It gives the actual finite Jacquet filtration on full
smooth categories. `leviJacquetInductionSupercuspidalFiltration` specializes it
to the same Levi and supercuspidal inducing data, with normalizer conjugates as
grades. These filtrations control the exponents in the induced-twist existence
argument. The regular intertwiner uses the identity grade `pqSupportGraded`
for two parabolics sharing the represented Levi.
[Weyl comparison](RationalInducedWeylConjugacyProof.md#representation-theoretic-dependencies)

### Adjointness

`Langlands.Aubert.General.FirstAdjointness.equiv` identifies
`Hom_G(A, i_P σ)` with `Hom_M(r_P A, σ)` for arbitrary smooth objects at
independent carrier universes. Its data are a semidirect decomposition and a
closed radical satisfying `IsUnimodularModulus` in a locally compact
nonarchimedean group. The support and finite-length arguments use it in
`supportCategoryInductionJacquet_of_decomposition_and_splitting`,
`exists_common_irreducible_of_jacquet_map`,
`CuspidalEmbedding.adjointOfJacquetMap` and
`hom_eq_zero_of_isCuspidalFor_of_induction`. In the Weyl comparison,
`RepresentedParabolic.leviFrobeniusReciprocity` transports the equivalence to
the represented Levi points, and
`RepresentedParabolic.leviFirstAdjointnessAdjunction` supplies the functor
adjunction at a common carrier universe.
[First adjointness](FirstAdjointness.md) ·
[Support dependencies](RationalSharpSupportRetentionProof.md#adjointness) ·
[Induced twist dependencies](../../Families/InducedTwistIrreducibilityProof.md#representation-theoretic-dependencies)

`RepresentedParabolic.leviSecondAdjointness` supplies `i_P ⊣ r_{\bar P}`
on whole smooth complex categories at carrier universe `max u v` for
opposite represented parabolics with the same embedded Levi and with point
intersection equal to that Levi. In
`inducedTwistQuotientPersistence_of_statements` this gives a nonzero map from
the inducing object to the opposite Jacquet module of a nonzero quotient
and transports the relevant exponent across the rank-one wall pairs.
[Second adjointness](../../Exponents/LeviSecondAdjointnessProof.md)

### Character independence

`rationalSameLeviGenericInductionIso` provides isomorphisms on a principal
open of unramified twists of each irreducible admissible inducing object. The
Weyl comparison extends the resulting character equality to the trivial
twist by continuity and density.
`Langlands.Character.exactK0CharacterRealization` uses
`Langlands.Character.distributionShortExactAdditivity` for actual short exact
sequences of admissible smooth complex objects.
`Langlands.Character.exactK0CharacterInjectivity` applies on the integral
exact K₀ of a locally profinite group with regular left Haar measure when all
finite-length objects are admissible. It uses
`Langlands.SmoothRep.irreducibleGrothendieckStatement` and
`Langlands.Character.finiteFamilyLinearIndependence`, the complex linear
independence of distribution characters of a finite family of pairwise
inequivalent irreducible admissible smooth objects. The proof of independence
uses `Langlands.FiniteSimpleTrace.eq_zero_of_sum_trace_eq_zero` for traces on
pairwise inequivalent finite-dimensional simple modules of a common Hecke
corner. Finite-length admissibility on the actual point groups supplies the
scope of the exact K₀ application.
[Finite-family independence](../../Character/FiniteFamilyProof.md) ·
[Weyl comparison](RationalInducedWeylConjugacyProof.md#representation-theoretic-dependencies)

`generalizedWeightSpace_independent` separates distinct generalized
eigencharacters in the inducing-exponent argument. The algebraic-group
structure and descent arguments use Dedekind independence
(`linearIndependent_monoidHom` and its algebra-map and field-automorphism
variants `linearIndependent_algHom_toLinearMap` and
`linearIndependent_toLinearMap`) and
`Langlands.GroupScheme.CharacterUnits.linearIndependent_unit` for distinct
algebraic characters as units of a coordinate algebra.
[Support dependencies](RationalSharpSupportRetentionProof.md#character-independence) ·
[Exactness detection](RationalSupportCategoryExactnessDetection.md#transitive-dependencies-on-classification-character-independence-the-geometric-lemma-and-adjointness)

### Classification-related results

`exists_cuspidal_embedding_in_levi` and
`RepresentedParabolic.leviCuspidalEmbedding` supply actual cuspidal embeddings
of irreducible smooth objects into normalized induction, in the standard
inside-Levi and represented-Levi settings respectively. The first uses
compactness of the inside-Levi parabolic quotients. The finite-length
arguments use `FiniteLengthAssembly.finiteLength_comp_surjective_iff` for
pullback along a surjective group homomorphism. The series witness
argument uses `Langlands.SmoothRep.isSubquotient_iff_exists` and
`Langlands.SmoothRep.IsSubquotient.of_iso_right`, which apply to arbitrary
smooth representations of a topological group over a commutative ring.
[Finite-length induction](DynamicInductionFiniteLength.md) ·
[Finite-length Jacquet restriction](DynamicJacquetFiniteLengthProof.md)

The Weyl branch uses `restrictedCorootChamber_nonempty`,
`RelativeRootReflectionData.exists_mem_openSimpleCorootFace`,
`leviUnramifiedRealPart_positiveCharacter` and
`GeometricLemmaIntersectionDatum.normalizedRealPart_piece_eq_sub_nonzeroCone_of_nonidentity`
for real unramified parameters and separation of the represented parabolic
pieces. `GeometricLemmaIntersectionDatum.exists_untwisted_sourceJacquetExponent_of_twisted_piece`
transfers a twisted piece's generalized eigencharacter back to the
untwisted source Jacquet module on its split component.
`nontrivial_leviInduction` supplies nonzero represented induction of a
nonzero inducing object. For the actual morphisms,
`pqRegularIntertwiningRestrictionEquiv` identifies induced intertwiners with
maps from the identity support piece under `IsPQRegular`, and
`exists_nonzero_oppositeJacquetMap` applies the represented second adjunction
to a nonzero map out of induction. These chamber, exponent and map results
are used in the proof of generic induced irreducibility and isomorphism.
[Induced twist dependencies](../../Families/InducedTwistIrreducibilityProof.md#representation-theoretic-dependencies) ·
[Regular intertwiner](RepresentedSameLeviRegularIntertwiner.md)

## Source

Cuspidal-series retention is the step needed to apply `#` again in Corollaire
3.9 (c) of A.-M. Aubert's *Dualité dans le groupe de Grothendieck de la
catégorie des représentations lisses de longueur finie d'un groupe réductif
p-adique* (Trans. Amer. Math. Soc. 347 (1995), printed p. 2189,
`aubert-1995-duality`). The deduction combines irreducibility from part (b)
on the same page with support retention in the sense of the 1996 erratum
(Trans. Amer. Math. Soc. 348 (1996), `aubert-1996-duality-erratum`).
The erratum defines `Alg({I})` on printed p. 4687 and forms `E#` in Remarques
(1) on p. 4690. The signed class-formula input uses the corrected two-sided
graded comparison. [Class formula proof](RationalSharpClassFormulaInputs.md)
