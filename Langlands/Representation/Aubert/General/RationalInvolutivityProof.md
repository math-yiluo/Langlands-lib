# Involutivity of the alternating operator on actual rational points

The module `Langlands.Representation.Aubert.General.RationalInvolutivityProof`
proves `Langlands.Aubert.General.RationalPointFamily.rationalInvolutivity`. Its
type is exactly `RationalInvolutivityStatement.{u, v}`, with independent
universes `u` and `v` and all quantifiers inside the published proposition.
[Target and normalization](RationalInvolutivityTarget.md)

The statement covers every nonarchimedean local field `k : Type u` of any
characteristic, every connected reductive group scheme `G` over `k`, every
maximal split torus `i` and every generic cocharacter `ν`. The rational points
`RationalPoint k G.X` carry the canonical `pointTopology`. The target supplies
the standard-cocharacter and relative-root-system hypotheses, closedness of
the actual parabolics and radicals, continuity of the projections, the
compact-limit condition on the radicals, and separate finite-length
preservation for normalized induction and normalized Jacquet restriction.
Under these premises the operator

`D = rationalAlternatingOperator = ∑_I (-1)^|I| i_I ∘ r_I`,

summed over all subsets `I` of the literal `SimpleRoot i ν`, satisfies
`D.comp D = LinearMap.id` on the whole exact finite-length Grothendieck group.
Representation carriers have universe `max (u + 1) v`. The group may be nonsplit
or non-quasisplit, and the simple-root type may be empty.

All names below have prefix `Langlands.Aubert.General.RationalPointFamily`
unless another namespace is given.

## Proof

The proof applies the reduction to the proved Weyl-conjugacy identity.

```lean
rationalInvolutivityStatement_of_inducedK0WeylConjugacy.{u, v}
  rationalInducedK0WeylConjugacy.{u, v}
```

- `rationalInvolutivityStatement_of_inducedK0WeylConjugacy` (module
  [`RationalTermTransitivityProof`](RationalTermTransitivityProof.md)) proves
  `RationalInducedK0WeylConjugacyStatement.{u, v} → RationalInvolutivityStatement.{u, v}`.
- `rationalInducedK0WeylConjugacy` (module
  [`RationalInducedWeylConjugacyProof`](RationalInducedWeylConjugacyProof.md))
  proves the entire proposition `RationalInducedK0WeylConjugacyStatement.{u, v}`.
  It gives Aubert's identity (1.2) in the normalizer-point formulation
  `i_J ∘ Ad(n) = i_I` on exact K0 for every normalizer point `n` carrying
  `L_I` to `L_J`. Here `Ad(n)` is inverse-conjugation pullback.

The theorem depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## The argument behind the two declarations

The reduction follows Aubert's proof of Theorem 1.7(3). It composes these
proved declarations.

1. **Signed-sum computation.** `rationalInvolutivityStatement_of_reductions`
   ([`RationalInvolutivityReduction`](RationalInvolutivityReduction.md)) derives
   the target from Levi intersection, finite-length preservation inside the
   standard Levis, induction compatibility
   `RationalInductionCompatibilityStatement` (Aubert Theorem 1.7(2), first
   equation), term transitivity and the top term. Its finite calculation is
   `Langlands.Aubert.General.involutivityStatement_of_inductionCompatibility` of
   [`InvolutivityReduction`](InvolutivityReduction.md). That theorem writes
   `D ∘ D = ∑_I (-1)^|I| i_I ∘ D_{L_I} ∘ r_I` by induction compatibility
   (`Langlands.Aubert.General.alternatingOperator_comp_alternatingTerm`), expands
   `D_{L_I}`, applies term transitivity and collapses the double sum by
   `Langlands.Aubert.General.sum_neg_one_pow_smul_sum_leviIndex` and
   `Langlands.Aubert.General.sum_superset_neg_one_pow_card`.
   Only the full index survives, and its term is the top term. For an empty
   simple-root type the full index is the empty index, with coefficient `+1`.
2. **Structural and finite-length inputs.**
   `Langlands.GroupScheme.standardLeviIntersection` proves the Levi
   intersection statement, a group-scheme statement.
   `rationalLeviFiniteLengthStatement`
   ([`RationalLeviFiniteLengthProof`](RationalLeviFiniteLengthProof.md)) proves
   that the normalized functors inside each standard Levi preserve finite
   length, from the target's ambient preservation premises.
3. **Transitivity and the top term.** `rationalTermTransitivity` proves
   `i_J ∘ (i^{L_J}_I ∘ r^{L_J}_I) ∘ r_J = i_I ∘ r_I` from the actual
   induction-in-stages and Jacquet-in-stages natural isomorphisms.
   `rationalTopTerm` proves `i_S ∘ r_S = id` through `alternatingTerm_univ_eq_id`.
   The standard-cocharacter comparison at zero identifies the full-index
   parabolic and Levi with the whole group and the radical with the trivial
   subgroup. The resulting endpoint isomorphism induces the identity on K0.
   [Full-index and empty-root identities](RationalEndpoint.md)
4. **Induction compatibility.**
   `rationalInductionCompatibility_of_expansion_and_inducedWeyl`
   ([`RationalInductionK0Assembly`](RationalInductionK0Assembly.md)) derives
   `D_G ∘ i_J = i_J ∘ D_{L_J}` from the geometric K0 expansion (Aubert (1.3))
   and induced K0 Weyl conjugacy (Aubert (1.2)). It builds the finite point
   Coxeter system `rootSpanPointCoxeterData` from the target's
   `HasRelativeRootSystem i` witness. It applies the Weyl conjugacy to the two
   fine standard Levis of each minimal double-coset representative. It then
   sums by `Langlands.Aubert.General.inductionCompatibility_of_geometricExpansion`,
   which uses the finite-Coxeter identity
   `Langlands.Group.RelativeWeylIndexing.signedIntersectionSum_eq_sum_subtype`.
5. **Geometric lemma on K0.** `rationalGeometricK0Expansion`
   ([`RationalGeometricK0Expansion`](RationalGeometricK0Expansion.md)) proves
   `RationalGeometricK0ExpansionStatement.{u, v}`. The composite `r_I ∘ i_J`
   is the sum of the actual normalized intersection terms over the minimal
   representatives.
6. **Weyl conjugacy on K0.** `rationalInducedK0WeylConjugacy` applies
   `rationalInducedK0WeylConjugacy_of_genericIso` to three proved theorems at
   carrier universe `max (u + 1) v`:
   `Langlands.Aubert.General.rationalPointsFiniteLengthAdmissible`,
   `Langlands.Aubert.General.dynamicLeviFiniteLengthAdmissible` and
   `rationalSameLeviGenericInductionIso`. The last gives, for an irreducible
   admissible `σ` of `L_J`, an isomorphism between the normalized inductions of
   `σ ⊗ χ` from `P_J` and from `n P_I n⁻¹` for all unramified `χ` in a nonzero
   principal open. The proved comparison with the lattice on irreducible
   classes extends the distribution comparison to finite-length inducing
   objects. Continuity extends equality from the dense open to the trivial
   twist. Character injectivity gives equality of the exact classes, and
  `Langlands.Aubert.General.inductionConjugationIso` identifies normalized
  induction from the original parabolic with normalized induction from its
  conjugate after inverse-conjugation pullback of the inducing representation.
  [Conjugation natural isomorphism](Conjugation.md)

The map equalities hold on the whole exact finite-length Grothendieck group.
The functor maps descend to the quotient by all actual short exact sequence
relations, including those from nonsplit sequences.

## Dependencies

The declaration check used Library commit
`2f926b7b4b36297290113dd0427a66f3baf74cd4` on 2 December 2026. Starting from the
theorem, the traversal followed the type and value dependencies of each
reached project declaration with `Lean.ConstantInfo.getUsedConstantsAsSet`
and found its defining module with `Environment.getModuleIdxFor?`. The traversal
was restricted to project declarations and reached 102,948 constants in 8,350
modules, including the theorem itself. Separate traversals from the reduction
and Weyl-conjugacy proof identify which argument uses each result below.

### Geometric lemma

- The reduction uses `rationalGeometricK0Expansion` for the actual standard
  rational-point family on exact K0. The expansion uses
  `Langlands.Geometric.closedSubgroupMackeyFiltration` and
  `Langlands.Geometric.closedOrbitSectionExtension` for the support
  filtration, and `Langlands.GroupScheme.standardParabolicPointsStatement_proof`
  for Bruhat indexing of parabolic double cosets. The two orbit correction
  characters cancel by `geometricEpsilon_mul_eq_one` on the actual common Levi.
  `Langlands.SmoothRep.filtrationGrothendieckStatement` gives the class sum.
  [Geometric expansion](RationalGeometricK0Expansion.md)
- The Weyl-conjugacy proof uses
  `Langlands.Aubert.General.RepresentedParabolic.representedGeometricLemma`
  on the full smooth categories for arbitrary represented rational
  parabolic pairs. The graded pieces are actual normalized inductions of
  conjugated normalized Jacquet modules. In the same namespace,
  `leviJacquetInductionSupercuspidalFiltration` specializes it to represented
  parabolic pairs with conjugate Levis and supercuspidal inducing data. Its
  normalizer-conjugate grades enter the generic supercuspidal irreducibility
  proof and the wall argument in `Langlands.Renard.AlgebraicFamily.irreducibleInducedTwistExistence`.
  The full self-Jacquet filtration is used by
  `Langlands.Renard.AlgebraicFamily.inducedTwistQuotientExclusion`.
  In the generic nonzero intertwiner, the represented geometric lemma
  supplies the orbit data for `exists_pointSeparations_isPQRegular` and
  `pqSupportGraded` identifies the identity grade of the support filtration.
  [Represented geometric lemma](../../Geometric/RepresentedGeometricLemmaProof.md) ·
  [Induced-twist proof](../../Families/InducedTwistIrreducibilityProof.md) ·
  [Generic intertwiner](RationalSameLeviGenericIntertwinerProof.md)

### Adjointness

The reduction uses the explicit
`Langlands.Aubert.General.FirstAdjointness.evaluation` and
`Langlands.Aubert.General.FirstAdjointness.evaluation_covariance` in the
Levi finite-length argument. The adjunctions are reached through Weyl
conjugacy.

- `Langlands.Aubert.General.FirstAdjointness.equiv` identifies
  `Hom_G(X, i_P σ)` with `Hom_M(r_P X, σ)` for smooth objects, with a
  closed radical and its unimodular modulus. In the represented setting,
  `Langlands.Aubert.General.RepresentedParabolic.leviFrobeniusReciprocity`
  gives this equivalence for actual Levi points. It gives the endomorphism
  bound in generic supercuspidal irreducibility and the Hom comparison in
  the generic nonzero intertwiner. The functor adjunction
  `Langlands.Aubert.General.RepresentedParabolic.leviFirstAdjointnessAdjunction`
  specializes `Langlands.Aubert.General.firstAdjointnessAdjunction` at
  carrier universe `max u v`. It is used by
  `Langlands.Renard.AlgebraicFamily.AdmissibleInducedIrreducibilityOpen.leviInduction_subrep_exists_fixed`
  to detect subrepresentations by compact open fixed vectors.
  [Represented Frobenius reciprocity](../../Exponents/LeviFrobeniusReciprocityProof.md)
- `Langlands.Aubert.General.RepresentedParabolic.leviSecondAdjointness`
  gives `i_P ⊣ r_{P̄}` on the full smooth categories at carrier universe
  `max u v`, for opposite represented parabolics whose common embedded Levi
  is their pointwise intersection. Its proof uses
  `Langlands.Aubert.General.nonempty_secondAdjunction_of_stableLift`.
  `Langlands.InducedTwistPersistence.exists_injective_oppositeJacquet_of_quotient`
  applies the adjunction to nonzero quotients, and the gallery argument uses
  it inside the represented wall Levis to transport the exponent.
  [Represented second adjointness](../../Exponents/LeviSecondAdjointnessProof.md)

### Character independence

In the Weyl-conjugacy argument, `Langlands.Character.exactK0CharacterRealization`
and `Langlands.Character.distributionShortExactAdditivity` give the
distribution-character map on exact K0. For a locally profinite group with
a regular left Haar measure and admissibility of its finite-length smooth
objects, `Langlands.Character.exactK0CharacterInjectivity` proves injectivity
on the whole group. It uses `Langlands.SmoothRep.irreducibleGrothendieckStatement`
to identify exact K0 with the free abelian group on actual irreducible classes,
and `Langlands.Character.finiteFamilyLinearIndependence` for the complex
linear independence of the characters of finite families of pairwise
inequivalent irreducible admissible objects. The independence proof applies
`Langlands.FiniteSimpleTrace.eq_zero_of_sum_trace_eq_zero` to traces on a
common Hecke corner. The two finite-length admissibility theorems in step 6
supply the hypotheses at the required universes.
[Injectivity on exact K0](../../Character/ExactK0InjectivityProof.md) ·
[Character independence](../../Character/FiniteFamilyProof.md)

### Cuspidal support

For generic induced irreducibility,
`Langlands.Aubert.General.RepresentedParabolic.leviCuspidalEmbedding`
chooses a represented parabolic with a nonzero supercuspidal Jacquet module
of an irreducible smooth object. An irreducible quotient of that module
gives an embedding of the object into actual normalized induction
(Renard VI.2.1). `Langlands.CuspidalSupport.rationalPointsIrreducibleAdmissible`
gives admissibility of irreducibles on actual reductive rational-point groups
(Renard VI.2.2). It is used by `Langlands.Renard.AlgebraicFamily.inducedIrreducibilityOpen`
and by finite-length admissibility through composition series. Its proof
reaches `Langlands.CuspidalSupport.QuasicuspidalEmbedding.exists_isCoatom_subrepresentation`
and `Langlands.CuspidalSupport.QuasicuspidalEmbedding.isIrreducible_of_isCoatom`,
the maximal-subrepresentation lemmas that give an irreducible quotient in the
quasicuspidal argument.
[Cuspidal embedding](../../Exponents/LeviCuspidalEmbeddingProof.md) ·
[Irreducible admissibility](../../CuspidalSupport/UniformAdmissibilityProof.md)

The Jacquet compression theorem `uniformCompressionStabilization` is used in
second adjointness. Its representation-theoretic inputs include the following
results for the actual rational-point groups and standard families over local
fields of either characteristic.

- `rationalCuspidalInducedEmbedding` embeds any smooth object into a finite
  sum of normalized inductions of cuspidal objects of the standard Levis.
  `Langlands.CuspidalSupport.rationalWholeCuspidalCategoryDecomposition`, used
  for that embedding, splits the full smooth category into the cuspidal factor
  and the factor whose objects have no nonzero cuspidal subquotient. The split
  uses both directions of the comparison in Renard VI.2.1(a) and (c) for each
  smooth object. `Langlands.Aubert.General.rationalCuspidalCompactRestriction`
  proves that vanishing of the normalized Jacquet modules along all proper
  actual standard parabolics implies compact support of all smooth-dual
  matrix coefficients on restriction to the actual common rational-character
  norm kernel. It uses the supplied special-vertex compact with its
  properties, simultaneous standard basis and finite Cartan covering.
  `Langlands.Aubert.General.RationalPointFamily.rationalCompactRestrictionCuspidal`
  proves the converse for the same norm kernel under the rational
  standard-family, topology, root-system and closed-radical hypotheses of
  its statement. [Forward comparison](RationalCuspidalCompactRestrictionProof.md) ·
  [Converse](RationalCompactRestrictionCuspidalProof.md) ·
  [Whole-category decomposition](../../CuspidalSupport/RationalWholeCuspidalDecompositionProof.md)
- `Langlands.CuspidalSupport.rationalCuspidalInertiaProductDecomposition`
  refines that splitting by the unramified-twist classes of irreducible
  cuspidals. It uses
  `Langlands.CuspidalSupport.rationalCuspidalInertiaDecomposition` for the
  proper-standard cuspidal case. The latter applies
  `Langlands.Aubert.General.rationalCuspidalCompactRestriction` to the
  irreducible cuspidal object and then uses
  `Langlands.CuspidalSupport.rationalCompactRestrictionInertiaDecomposition`
  for that irreducible with compact smooth-dual coefficients on the norm
  kernel. [Cuspidal inertia decomposition](../../CuspidalSupport/RationalCuspidalInertiaDecompositionProof.md)
- `Langlands.CuspidalSupport.rationalCuspidalInertiaFiniteness` gives
  finitely many cuspidal inertia classes with nonzero fixed vectors at
  each compact open level.
  `Langlands.CuspidalSupport.rationalUniversalSmallProgenerator` constructs
  a small progenerator in the cuspidal inertia block of an irreducible
  cuspidal object by compactly inducing its full restriction from the norm kernel.

The same branch reaches the norm-kernel results
`Langlands.CuspidalSupport.rationalNormKernelFiniteRestriction` (finite
semisimple restriction of irreducibles),
`Langlands.CuspidalSupport.rationalNormKernelTwistEquivalence` (equivalence
of restricted irreducibles and unramified twist equivalence),
`Langlands.CuspidalSupport.rationalNormKernelFixedLevelFiniteness` (finitely
many irreducible compact-coefficient classes with fixed vectors at a given
level), and `Langlands.CuspidalSupport.rationalNormKernelUniformSupport`
(a uniform compact bound on the supports of the fixed-level coefficients).
It also reaches the compact averaging and vanishing lemmas
`Langlands.CuspidalSupport.HarishChandra.averageMap_apply_mem` and
`Langlands.CuspidalSupport.HarishChandra.exists_eq_zero_of_eventually_dual`.
In all, 549 constants from 75 `Langlands.Representation.CuspidalSupport`
modules are reached. The reduction's Levi finite-length argument also
reaches `Langlands.CuspidalSupport.JacquetLength.compSubrepresentationOrderIso`,
the subrepresentation order isomorphism for pullback by a surjective
monoid map.
[Uniform compression stabilization](../../Exponents/UniformCompressionStabilization.md)

### Classification-related declarations

The declaration traversal reaches 17 constants in five modules under
`Langlands.Representation.Classification`. They are the following results and
an auxiliary equation generated for `isSubquotient_iff_exists`.

- `Langlands.FiniteLengthAssembly.finiteLength_of_surjective`,
  `Langlands.FiniteLengthAssembly.finiteLength_comp_surjective_iff` and
  `Langlands.FiniteLengthAssembly.length_comp_surjective` concern finite
  length under surjective intertwiners or pullback along surjective monoid
  maps.
- `Langlands.isIrreducible_iff_of_equiv`,
  `Langlands.isAdmissible_of_smoothContragredient`,
  `Langlands.isIrreducible_smoothContragredient_iff_of_bidual`,
  `Langlands.isIrreducible_of_smoothContragredient` and
  `Langlands.eq_zero_of_smoothDual_annihilates` give elementary irreducibility
  and smooth duality comparisons.
- `Langlands.SmoothRep.isSubquotient_iff_exists`,
  `Langlands.SmoothRep.IsSubrepresentation.isSubquotient`,
  `Langlands.SmoothRep.IsQuotient.isSubquotient`,
  `Langlands.SmoothRep.IsSubquotient.of_iso_right`,
  `Langlands.SmoothRep.hom_hom_injective` and
  `Langlands.SmoothRep.hom_hom_surjective` concern actual smooth subquotients
  and their morphisms.
  `Langlands.Classification.SegmentHeadSupport.exists_irreducible_subrepresentation`
  and `Langlands.Classification.SegmentHeadSupport.isSubquotient_trans`
  supply existence of an irreducible subrepresentation of a nonzero
  finite-length object and transitivity of the subquotient relation.

The 87 constants in 11 modules under `Langlands.Representation.LanglandsClassification`
all arise through Weyl conjugacy. The generic irreducibility argument from
Konno's Theorem 4.2 uses exponent comparison and wall crossing.
`Langlands.GroupScheme.restrictedCorootChamber`,
`Langlands.GroupScheme.openSimpleCorootFace` and
`Langlands.GroupScheme.RelativeRootReflectionData.exists_mem_openSimpleCorootFace`
are root-system definitions and the face existence theorem. In
`Langlands.Aubert.General.RepresentedParabolic`, the other ingredients are
listed below.

- `leviUnramifiedCharacters`, `leviUnramifiedRealPart`,
  `leviPositiveParameterFunctional`, `leviPositiveUnramifiedCharacter`,
  `leviUnramifiedRealPart_positiveCharacter` and `leviUnramifiedFullRealPart`,
  with their restriction and Weyl-action formulas for the real parts of
  unramified parameters of represented Levis.
- `GeometricLemmaIntersectionDatum.normalizedRealPart_piece_eq_sub_nonzeroCone_of_nonidentity`,
  `GeometricLemmaIntersectionDatum.character_comp_piece_eq_normalizerPullback`
  and `GeometricLemmaIntersectionDatum.normalizedRealPart_piece_eq_of_normalizerCorrection`,
  which compare those real parts across actual geometric terms.
- `pqRegularIntertwiningRestrictionEquiv`, which identifies the space of
  intertwiners of the two regular inductions with the Hom space on the
  boundary support piece for represented parabolics with a common Levi.
  `nontrivial_leviInduction`, `exists_nonzero_oppositeJacquetMap`,
  `leviJacquet_map_surjective` and `leviInductionEquivOfEquiv` give
  nonvanishing, surjectivity and isomorphism transport for the actual
  functors. `Langlands.isGeneralizedEigencharacter_of_isGeneralizedWeight`
  transports a generalized weight to a generalized eigencharacter.

The declaration closure contains no Langlands quotient classification theorem.

## Source

Anne-Marie Aubert (1995), `aubert-1995-duality`, SHA-256
`57af9c46769f6edd8e142ddaf465e89acfa2f2147db222d26879a28a06df9693`,
Definition 1.5 and Theorem 1.7(2)–(3), printed pp. 2181–2183 (PDF pp. 3–5).
The argument uses induction compatibility, transitivity (1.1) and the
vanishing of `∑_{K ⊆ I ⊆ S} (-1)^|I|` for `K ≠ S`. It supplies Aubert's
identities (1.2) and (1.3) through the proved rational-point theorems of
steps 6 and 5, respectively.

David Renard, *Représentations des groupes réductifs p-adiques*, French edition
of 9 July 2026, `renard-2026-representations-groupes-reductifs-padiques`,
SHA-256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`,
VI.2.1, printed pp. 137–139 (PDF pp. 143–145). The two compact-restriction
comparisons implement (a) implies (c) and (c) implies (a) with the
proper-standard convention in Remark 1.
