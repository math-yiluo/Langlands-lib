# Aubert commutation with the smooth contragredient on rational points

In `Langlands.Representation.Aubert.General.RationalContragredientCommutationProof`,
`Langlands.Aubert.General.RationalPointFamily.rationalContragredientCommutation`
proves `RationalContragredientCommutationStatement.{u, v}`. The theorem has the
exact type of the unapplied proposition, with independent universes `u` and
`v` and representation carriers in `max (u + 1) v`. [Target](RationalContragredientTarget.md)

For a connected reductive group scheme over a nonarchimedean local field, the
identity is `D.comp c = c.comp D` on the exact finite-length Grothendieck group
of the actual rational-point group. Here `D` is `rationalAlternatingOperator`,
with coefficients `(-1)^|I|` on normalized induction after normalized Jacquet
restriction for each subset `I` of `SimpleRoot i ν`. The map `c` is the actual
smooth `contragredientK0`. The scope includes positive characteristic, nonsplit
and non-quasisplit groups, and the empty simple-root type. The proposition
uses the canonical `pointTopology`, a maximal split torus, a generic
cocharacter and the actual standard subgroup families. It retains its
structural and topological premises and the separate finite-length premises
for normalized induction, normalized Jacquet restriction and the ambient
smooth dual. `compactOpenCofinal_of_nonarchimedean` supplies compact-open
cofinality from the displayed group topology.

## Proof

The Lean term applies
`rationalContragredientCommutation_of_admissibility_and_inducedWeyl`
to the following three inputs. [Assembly](RationalContragredientAssembly.md)

| Input | Proof |
| --- | --- |
| Admissibility of ambient finite-length objects | `Langlands.Aubert.General.rationalPointsFiniteLengthAdmissible.{u, max (u + 1) v}`. [Proof](RationalFiniteLengthAdmissibleProof.md) |
| Admissibility of finite-length objects on the dynamic Levi | `Langlands.Aubert.General.dynamicLeviFiniteLengthAdmissible.{u, max (u + 1) v}`. [Proof](DynamicLeviFiniteLengthAdmissibleProof.md) |
| Induced Weyl conjugacy on actual finite-length classes | `rationalInducedClassWeylConjugacy_of_inducedK0WeylConjugacy` applied to `rationalInducedK0WeylConjugacy.{u, v}`. The conversion evaluates the equality of K₀ maps on the class of each actual inducing object. [Conversion](InducedWeylClassComparison.md) · [Weyl conjugacy](RationalInducedWeylConjugacyProof.md) |

For an ambient finite-length smooth object `A`, `rationalNaturalJacquetDuality`
identifies the standard normalized Jacquet module of `A∨` with the smooth
dual of the opposite Jacquet module of `A`, on their common Levi. Its stable
pairing uses a Levi-central contracting element, opposite Iwahori bases and
reciprocal Haar characters. After proving finite length of the opposite
Jacquet module by transport, the assembly applies
`rationalNaturalInductionDuality` to it over the common Levi. The latter
identifies the induction of the smooth dual with the smooth dual of the
same-parabolic induction, by the integral pairing on the compact parabolic
quotient with the Haar modulus comparison. The two admissibility inputs
allow `finiteLengthJacquetDualityIso` and `finiteLengthInductionDualityIso`
to use these natural families at the respective finite-length objects.
[Jacquet duality](RationalJacquetDualityProof.md) · [Induction duality](RationalInductionDualityProof.md)

`Langlands.GroupScheme.relativeWeylCoxeter`, `Langlands.GroupScheme.standardLeviConjugation`
and `Langlands.GroupScheme.standardAssociatedOppositeTransport` give the
relative Weyl system and the subgroup comparisons used in
`associatedOpposite_mem_of_structural`. The longest normalizer lifts identify
the opposite parabolic, Levi and radical for `I` with the standard family at
`associatedSubsetEquiv cs I` for the resulting Coxeter system `cs`. In
`contragredientTermComparison_of_duality_of_weylConjugacy`,
`jacquetConjugationIso` transports the finite length of the standard Jacquet
module back to the opposite Jacquet module. For that opposite module,
`conjugateInductionClass_eq_of_weylConjugacy` compares induction from `P_I`
and its opposite via conjugation to the associated standard parabolic and
the induced Weyl class identity. `inductionJacquetConjugationIso` identifies
the full opposite induction–Jacquet term with the standard term at the
associated subset. Applying the smooth-dual map to the resulting equality
of induced classes gives the term of `D.comp c` at `I` as the term of
`c.comp D` at the associated subset.
`card_associatedSubsetEquiv` preserves `|I|`, so the signs agree in the
reindexed sum. `contragredientCommutation_of_termComparison` uses
`FiniteLengthGrothendieckGroup.hom_ext_object` to obtain equality of the
integer-linear maps on the whole group with its short-exact-sequence relations.
[Weyl reduction](RationalContragredientWeylReduction.md) · [Signed sums](ContragredientReduction.md)

## Weyl conjugacy on exact classes

`rationalInducedK0WeylConjugacy` uses the two represented parabolics with a
common Levi obtained by conjugating one of the standard parabolics.
`rationalSameLeviGenericInductionIrreducibility` applies
`Langlands.Renard.AlgebraicFamily.inducedIrreducibilityOpen` and
`Langlands.Renard.AlgebraicFamily.irreducibleInducedTwistExistence` to find
principal opens of irreducibility for the two inductions of any irreducible
admissible Levi object twisted by the same unramified character.
`rationalSameLeviGenericInductionIso` intersects them with the open from
`rationalSameLeviGenericNonzeroIntertwiner` and uses
`SmoothRep.nonempty_iso_of_isIrreducible_of_ne_zero` on the common open.
`rationalInducedK0WeylConjugacy_of_genericIso` extends the resulting
character comparison from irreducible objects to any finite-length inducing
object, using exact K₀ and products of nonzero polynomials.
[Induced Weyl conjugacy](RationalInducedWeylConjugacyProof.md)

`inductionK0_comp_conjugationK0_of_rationalPrincipalOpen` extends distribution
equality to the trivial twist by
`continuous_normalizedUnramifiedInductionDistribution` on each test function
and `dense_leviUnramifiedPrincipalOpen` on the full Levi unramified torus.
`Langlands.Character.exactK0CharacterRealization` and
`Langlands.Character.distributionShortExactAdditivity` make the distribution
character a map on exact K₀. For a locally profinite group with regular left
Haar measure and admissible finite-length smooth complex objects,
`Langlands.Character.exactK0CharacterInjectivity` recovers the equality of
classes. It uses `Langlands.SmoothRep.irreducibleGrothendieckStatement` to
express exact classes in the irreducible basis and
`Langlands.Character.finiteFamilyLinearIndependence` for the distribution
characters of a finite family of pairwise inequivalent irreducible admissible
smooth complex representations. The latter compares traces on a common Hecke
corner using `Langlands.FiniteSimpleTrace.eq_zero_of_sum_trace_eq_zero` for
finite-dimensional pairwise inequivalent simple modules.
[Continuity and density](RationalInducedWeylGenericIsoReduction.md) · [Exact K₀ injectivity](../../Character/ExactK0InjectivityProof.md) · [Character independence](../../Character/FiniteFamilyProof.md)

## Transitive representation-theoretic dependencies

In the following paragraphs, represented parabolic lemmas are in
`Langlands.Aubert.General.RepresentedParabolic` unless another namespace is given.

**Geometric lemma.** `representedGeometricLemma` gives the natural support
filtration of `r_Q ∘ i_P` on the whole smooth category for actual represented
rational parabolic pairs. Its grades use normalized induction, conjugation
and normalized Jacquet restriction for the intersection data. The
induced-twist quotient exclusion uses the self-Jacquet filtration, and
`leviJacquetInductionSupercuspidalFiltration` gives the same-Levi
normalizer-conjugate grades used for the supercuspidal endomorphism bound and
for persistence through wall Levis. For the generic nonzero intertwiner,
`exists_pointSeparations_isPQRegular` uses the geometric lemma to obtain the
double-coset and intersection terms. `pqSupportGraded` supplies the identity
grade of `r_Q ∘ i_P`, and `pqRegularIntertwiningRestrictionEquiv` uses its
quotient map and Frobenius reciprocity.
[Geometric lemma](../../Geometric/RepresentedGeometricLemmaProof.md) · [Induced twists](../../Families/InducedTwistIrreducibilityProof.md#representation-theoretic-dependencies) · [Regular intertwiner](RepresentedSameLeviRegularIntertwiner.md)

**Adjointness.** `Langlands.Aubert.General.FirstAdjointness.equiv` and
`Langlands.Aubert.General.firstAdjointnessAdjunction` give
`Hom_G(X, i_P σ) ≃ Hom_M(r_P X, σ)` for smooth objects of an actual semidirect
parabolic decomposition with closed radical and unimodular radical modulus.
`leviFrobeniusReciprocity` and `leviFirstAdjointnessAdjunction` give the
represented forms used for the intertwiner, irreducibility and cuspidal
embedding. `leviSecondAdjointness` is `i_P ⊣ r_{\bar P}` on the whole smooth
category at carrier universe `max u v` for opposite represented parabolics
sharing the embedded Levi. It embeds the inducing object in the opposite
Jacquet module of a nonzero quotient and applies again to wall-Levi pairs
in the quotient-exponent persistence argument. Its stable-lift construction
uses `Langlands.Aubert.General.nonempty_secondAdjunction_of_stableLift` and
`Langlands.Aubert.General.RationalPointFamily.uniformCompressionStabilization`.
The dependency chain also uses `Langlands.Induction.compactInductionAdjunction`
for an open subgroup and `Langlands.SmoothRep.frobeniusChainAdjunction`,
`contragredientAdjunction` and `toRepSmoothPartAdjunction` in the categorical
constructions for smooth representations.
[Frobenius reciprocity](../../Exponents/LeviFrobeniusReciprocityProof.md) · [Second adjointness](../../Exponents/LeviSecondAdjointnessProof.md)

**Cuspidal support and admissibility.** `leviCuspidalEmbedding` (Renard VI.2.1,
Corollary) embeds an irreducible smooth representation into actual normalized
induction of an irreducible supercuspidal. It uses a minimal nonzero Jacquet
module and an irreducible quotient of it. The uniform-compression argument
uses `Langlands.Aubert.General.RationalPointFamily.rationalCuspidalInducedEmbedding`
(Renard VI.7.2), which embeds a smooth object into the finite sum of normalized
standard inductions of cuspidal pieces of its Jacquet modules. It uses
`Langlands.CuspidalSupport.rationalWholeCuspidalCategoryDecomposition`, the
first split of Renard VI.3.5 into cuspidal and remaining factors of the whole
smooth category, and the norm-kernel compact-coefficient comparison in
`Langlands.Aubert.General.rationalCuspidalCompactRestriction` and
`Langlands.Aubert.General.RationalPointFamily.rationalCompactRestrictionCuspidal`.
The compression dependencies in `Langlands.CuspidalSupport` also include
`rationalCuspidalInertiaDecomposition` and `rationalCuspidalInertiaProductDecomposition`
for unramified-twist blocks, `rationalCuspidalInertiaFiniteness` for the cuspidal
inertia classes visible at each compact open level, `rationalNormKernelUniformSupport`
and `rationalNormKernelFixedLevelFiniteness` for coefficient support and
finiteness on the actual norm kernel, and `rationalUniversalSmallProgenerator`
for compact induction from that kernel on a cuspidal block.
`Langlands.CuspidalSupport.rationalPointsIrreducibleAdmissible` gives
admissibility for irreducibles on actual rational points.
`SmoothRep.isAdmissible_of_finiteLength_of_irreducible` extends it by length
induction. The dynamic-Levi theorem uses the same result on the connected
reductive representative of the centralizer and transports it along
`rationalPointSubgroupHomeomorph`.
[Cuspidal embedding](../../Exponents/LeviCuspidalEmbeddingProof.md) · [Finite induced-cuspidal embedding](../../CuspidalSupport/RationalCuspidalInducedEmbeddingProof.md) · [Uniform compression](../../Exponents/UniformCompressionStabilization.md) · [Irreducible admissibility](../../CuspidalSupport/UniformAdmissibilityProof.md)

**Classification.** The induced-twist comparison uses cuspidal embeddings,
root chambers and Jacquet exponents in the proofs of existence and openness
of irreducible twists. The transitive type and value dependencies in
`Langlands.Representation.Classification` are generic representation lemmas:

- `FiniteLengthAssembly.length_comp_surjective` and
  `finiteLength_comp_surjective_iff` for group pullback, using the order
  equivalence `CuspidalSupport.JacquetLength.compSubrepresentationOrderIso`.
- `Classification.SegmentHeadSupport.isSubquotient_trans` and
  `exists_irreducible_subrepresentation` for subquotients and irreducible
  subrepresentations of smooth representations.
- `eq_zero_of_smoothDual_annihilates`, `isAdmissible_of_smoothContragredient`,
  `isIrreducible_iff_of_equiv`, `isIrreducible_of_smoothContragredient` and
  `isIrreducible_smoothContragredient_iff_of_bidual` for duality, admissibility
  and irreducibility.
- `SmoothRep.hom_hom_injective`, `SmoothRep.hom_hom_surjective`,
  `SmoothRep.isSubquotient_iff_exists`, `SmoothRep.IsQuotient.isSubquotient`,
  `SmoothRep.IsSubrepresentation.isSubquotient` and
  `SmoothRep.IsSubquotient.of_iso_right` for intertwiners and subquotients.

The declared dependency closure excludes the Langlands quotient classification.

## Source

Anne-Marie Aubert, *Dualité dans le groupe de Grothendieck de la catégorie des
représentations lisses de longueur finie d’un groupe réductif p-adique* (1995),
`aubert-1995-duality`, SHA-256
`57af9c46769f6edd8e142ddaf465e89acfa2f2147db222d26879a28a06df9693`, Definition 1.5
and Theorem 1.7(1), printed p. 2181 / PDF p. 3. Aubert deduces (1) from (1.4).
The Lean proof implements the Jacquet-duality comparison with actual opposite
parabolics and uses the induced-class identity corresponding to (1.2) to
reindex the alternating sum. The Weyl proof derives that identity through
generic isomorphisms and distribution characters.
