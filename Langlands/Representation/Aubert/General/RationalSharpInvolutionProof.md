# The double-sharp isomorphism on the actual rational-point families

`Langlands.Aubert.General.RationalPointFamily.rationalSharpInvolution` proves
`RationalSharpInvolutionStatement.{u, v}`. For every object `E` in the
cuspidal series of `L_I`, it gives `Nonempty` of a `SmoothRep` isomorphism
from `(E#)#` to `E`. Both occurrences of `#` in the conclusion are
`StandardComplex.sharpObject` at the same `I`, the terminal cokernel
at degree `|S| − |I|`.
[Exact target](RationalSharpConsequenceTargets.md)

The theorem takes the canonical `pointTopology` on `RationalPoint k G.X`
for a connected reductive group scheme over a nonarchimedean local field.
It retains the target's structural hypotheses on the actual maximal split
torus, generic cocharacter, simple-root labels and standard point families.
The scope includes positive characteristic, nonsplit and non-quasisplit
groups, and relative rank zero. The universe parameters `u` and `v` are
independent, with representation carriers in `Type (max (u + 1) v)`.

## Proof

The proof applies `rationalSharpInvolutionStatement_of_inputs` with five
arguments, each built from proved theorems.

| Input | Lean evidence |
| --- | --- |
| Finite-length preservation under normalized induction | `Langlands.Aubert.General.dynamicInductionFiniteLength.{u, max (u + 1) v}` |
| Finite-length preservation under normalized Jacquet restriction | `Langlands.Aubert.General.dynamicJacquetFiniteLength.{u, max (u + 1) v}` |
| Involutivity on the actual exact finite-length Grothendieck group | `rationalInvolutivityStatement_of_inducedK0WeylConjugacy rationalInducedK0WeylConjugacy` |
| Signed class formula on the support category | `rationalSharpClassFormula` |
| Cuspidal-series retention at an associated standard index | `rationalSharpCuspidalSeries_of_supportRetention_of_irreducible rationalSharpSupportRetention rationalSharpIrreducible` |

The reduction uses `rationalWeylComparison` for the normalizer and centralizer
comparisons, `isClosed_standard_parabolic` and `continuous_standard_projection`
for the standard parabolic, and `standard_induction_preservesFiniteLength`
and `standard_jacquet_preservesFiniteLength` to transport the dynamic results.
`standardParabolicFiniteLength` combines preservation with exactness to build
the maps defining the unadjusted operator `D_G`.
[Rational reduction](SharpInvolutionReduction.md#rational-section)

`rationalSharpSupportRetention` uses `rationalSupportCategoryInductionJacquet`
to keep `E#` in `Alg({I})` by closure under the finite degree term and its
quotient. The cuspidal-series reduction takes the irreducible `E#` as its own
subquotient, extracts the association and Levi-conjugation witnesses from
support membership, and applies `isLeviCuspidal_conjugation` and
`isIrreducible_comp_continuousMulEquiv_iff` to the inducing representation.
It thus gives a standard index `I'` whose cuspidal series contains `E#`.
[Support retention](RationalSharpSupportRetentionProof.md) ·
[Cuspidal-series reduction](RationalSharpCuspidalSeriesReduction.md#rational-assembly)

`sharpInvolutionTarget_of_classFormula` applies series retention twice to
obtain irreducibility of the successive cokernels at `I` and `I'`. It
obtains finite length from irreducibility and uses
`IsInCuspidalSeries.isInSupportCategory` with `rootAssociation_one` to apply
the class formula at each of these indices. The signs cancel because
`rootAssociation_card_eq` gives `|I| = |I'|`. Evaluating `D_G² = id` at
`[E]` then gives equality of the resulting double-cokernel class with
`[E]`. `SmoothRep.ofRepresentation_eq_irreducible_iff` recovers an
equivariant linear equivalence from this equality, using finite length
of the double cokernel and irreducibility of `E`. The reduction converts it
to a categorical isomorphism by `SmoothRep.mkIso` and composes it with the
`eqToIso` from `sharpObject_eq_of_card_eq`. This compares the outer
cokernels at `I` and `I'` by equality of their terminal degrees and
gives the claimed isomorphism with both cokernels at `I`.
[Generic reduction](SharpInvolutionReduction.md#generic-reduction) ·
[Exact class detection](../../Smooth/IrreducibleClassDetection.md)

## Transitive dependencies

The involutivity argument uses
`rationalInductionCompatibility_of_expansion_and_inducedWeyl` with
`rationalGeometricK0Expansion` and `rationalInducedK0WeylConjugacy`. The
operator computation supplies `GroupScheme.standardLeviIntersection`,
`rationalLeviFiniteLengthStatement`, `rationalTermTransitivity` and
`rationalTopTerm` to `rationalInvolutivityStatement_of_reductions`.
`sum_neg_one_pow_smul_sum_leviIndex` performs the finite signed cancellation,
and the full-index term is the identity, including in relative rank zero.
[Induction compatibility](RationalInductionK0Assembly.md) ·
[Involutivity](RationalTermTransitivityProof.md#conditional-involutivity)

`rationalSharpClassFormula` uses `rationalSharpClassFormula_of_association`
with `rationalCorrectedGradedVanishing`, `rationalSupportCategoryInductionJacquet`,
`rationalSupportCategoryExactnessDetection` and `rationalCuspidalSupportAssociation`.
The irreducibility argument reaches the same compatibility and involutivity
identities and takes its class formula from `rationalSharpClassFormulaReduction`
with `rationalSupportCategoryJacquetVanishing` as its fourth input. The first
three inputs are corrected graded vanishing, stability and exactness detection.
The proof of irreducibility uses the composition-length comparison for the
actual cokernel, with the cuspidal induction containing `E` as a subquotient.
[Class formula ledger](RationalSharpClassFormulaProof.md#dependency-ledger) ·
[Irreducibility ledger](RationalSharpIrreducibleProof.md#transitive-representation-theoretic-dependencies)

### Geometric lemma

- `rationalGeometricK0Expansion` supplies the exact Grothendieck-group
  identity for the actual `r_J i_I`, as a sum of the actual normalized
  geometric terms indexed by minimal Weyl double-coset representatives.
  Its proof uses `rationalGeometricK0Expansion_of_standardParabolicPoints`,
  `geometricK0Expansion_of_points_of_balance` and the Haar normalization
  identity `geometricEpsilon_mul_eq_one`.
  [Exact geometric expansion](RationalGeometricK0Expansion.md)
- The induction finite-length and support proofs reach
  `exists_pointInducedJacquetGeometricFiltration` and
  `pointInducedJacquetGeometricFiltration_of_leviWeyl` for the literal
  standard families. They give a filtration of `r_J i_I σ` for smooth
  inducing objects, with grades identified by `jacquetSupportGeometricTermIso`.
  `inductionSupportOrbitIso` uses `Langlands.Geometric.closedSubgroupMackeyFiltration`.
  The class formula also reaches `rationalCorrectedGradedTransitionStatement`
  and `CorrectedFiltration.stepGradedMap`, whose orbit restriction and
  quotient integration describe the actual maps of the corrected complex
  on the surviving minimal two-sided cells.
  [Induced Jacquet filtration](RationalInducedJacquetGeometricFiltration.md) ·
  [Class formula routes](RationalSharpClassFormulaProof.md#geometric-lemma-renard-vi51)
- In the induced Weyl comparison, `RepresentedParabolic.representedGeometricLemma`
  provides the normalized Jacquet filtration for arbitrary represented
  rational parabolic pairs. `leviJacquetInductionSupercuspidalFiltration`
  gives its same-Levi supercuspidal specialization with normalizer-conjugate
  grades. These are used for irreducible twists and exponent transport.
  `RepresentedParabolic.exists_pointSeparations_isPQRegular` also uses the
  double-coset intersection terms, and `pqSupportGraded` identifies the
  identity grade used to obtain a nonzero intertwiner between the two
  induced twists.
  [Induced Weyl comparison](RationalInducedWeylConjugacyProof.md#representation-theoretic-dependencies)

### Character independence

`rationalInducedK0WeylConjugacy_of_genericIso` applies the actual
same-Levi isomorphism on a dense principal open of twists. Continuity
of `continuous_normalizedUnramifiedInductionDistribution` extends
distribution equality to the trivial twist. The class comparison uses
`Langlands.Character.exactK0CharacterRealization`, built with
`Langlands.Character.distributionShortExactAdditivity` for actual short
exact sequences of admissible smooth complex representations.
`Langlands.Character.exactK0CharacterInjectivity` then uses
`Langlands.SmoothRep.irreducibleGrothendieckStatement` and
`Langlands.Character.finiteFamilyLinearIndependence`. The latter is
independence of the distribution characters of a finite family of
pairwise inequivalent irreducible admissible representations of a locally
profinite group with regular left Haar measure. Its trace step is
`Langlands.FiniteSimpleTrace.eq_zero_of_sum_trace_eq_zero` for finite
families of pairwise inequivalent finite-dimensional simple modules.
`rationalPointsFiniteLengthAdmissible` supplies the admissibility scope
for injectivity on the whole exact group of the rational points, and
`dynamicLeviFiniteLengthAdmissible` supplies it on the inducing Levi.
[Induced Weyl argument](RationalInducedWeylConjugacyProof.md) ·
[Exact character injectivity](../../Character/ExactK0InjectivityProof.md)

The generic comparison uses `generalizedWeightSpace_independent` for
distinct generalized eigencharacters on Jacquet modules. The structural
branches through the support proofs and the parabolic-quotient results use
Dedekind independence `linearIndependent_monoidHom` for multiplicative maps
into a domain and the algebra-map versions
`linearIndependent_algHom_toLinearMap` and `linearIndependent_toLinearMap`
in descent arguments. They use
`Langlands.GroupScheme.CharacterUnits.linearIndependent_unit` for rational
characters as units of an affine group scheme's coordinate algebra. The
class formula and support-retention ledgers give the algebraic scopes and
other independence results used by those branches.
[Class formula ledger](RationalSharpClassFormulaProof.md#character-independence) ·
[Support retention ledger](RationalSharpSupportRetentionProof.md#character-independence)

### Adjointness

`Langlands.Aubert.General.FirstAdjointness.equiv` is the linear equivalence
`Hom_G(A, i_P σ) ≃ Hom_M(r_P A, σ)` for the actual normalized functors,
for all smooth objects of a locally compact nonarchimedean group with a
semidirect parabolic decomposition and closed radical of unimodular modulus.
The finite-length and support arguments reach it through
`CuspidalEmbedding.adjointOfJacquetMap`, `JacquetCommonConstituent.of_nontrivial_jacquet`,
`hom_eq_zero_of_isCuspidalFor_of_induction` and
`supportCategoryInductionJacquet_of_decomposition_and_splitting`. The Levi
finite-length comparison uses the evaluation and covariance lemmas
`FirstAdjointness.evaluation` and `FirstAdjointness.evaluation_covariance`.
[Class formula adjointness](RationalSharpClassFormulaProof.md#adjointness) ·
[Levi finite length](RationalLeviFiniteLengthProof.md)

The represented versions `RepresentedParabolic.leviFrobeniusReciprocity`
and `RepresentedParabolic.leviFirstAdjointnessAdjunction` transport first
adjointness to the actual represented Levi points. The generic comparison
uses them in the irreducible-twist and nonzero-intertwiner arguments.
`RepresentedParabolic.leviSecondAdjointness` gives `i_P ⊣ r_{\bar P}` on the
whole smooth complex category at carrier universe `max u v` for opposite
represented parabolics with a common Levi embedding and point intersection
that Levi. The generic-twist argument uses this through
`inducedTwistQuotientPersistence_of_statements` to locate the inducing
exponent in the Jacquet module of a quotient and to transport it across
rank-one walls.
[Induced-twist dependencies](../../Families/InducedTwistIrreducibilityProof.md#representation-theoretic-dependencies) ·
[Second adjointness](../../Exponents/LeviSecondAdjointnessProof.md)

### Classification and cuspidal support

The classification-related representation inputs are cuspidal embeddings,
exponent and chamber lemmas, and transport of finite length and subquotients.
`exists_cuspidal_embedding_in_levi` and
`RepresentedParabolic.leviCuspidalEmbedding` give embeddings of irreducible
smooth objects into actual normalized inductions of irreducible cuspidal
data, in the dynamic finite-length and generic-twist arguments. The latter
also uses `restrictedCorootChamber_nonempty`,
`leviUnramifiedRealPart_positiveCharacter`,
`GeometricLemmaIntersectionDatum.exists_untwisted_sourceJacquetExponent_of_twisted_piece`
and `nontrivial_leviInduction` for real chamber nonemptiness, realization
of the unramified parameter, transport of generalized Jacquet exponents,
and nonzero represented induction. The finite-length branches use
`FiniteLengthAssembly.finiteLength_comp_surjective_iff` and
`FiniteLengthAssembly.length_comp_surjective` for pullback along a
surjective monoid map, and
`SmoothRep.isSubquotient_iff_exists` and related lemmas for arbitrary smooth
objects. The support branch uses the actual association theorem
`rationalCuspidalSupportAssociation` for standard cuspidal supports of an
irreducible smooth object. The algebraic classifications in these branches
include `Langlands.GroupScheme.localRankOneClassification` for absolutely
almost simple simply connected groups of local split rank one, and
`Langlands.GroupScheme.splitHighestWeightClassification` for algebraic
representations with a supplied split pinning.
[Induction finite length](DynamicInductionFiniteLength.md) ·
[Jacquet finite length](DynamicJacquetFiniteLengthProof.md#dependencies-on-classification-modules) ·
[Cuspidal support](RationalCuspidalSupportAssociationProof.md) ·
[Class formula ledger](RationalSharpClassFormulaProof.md#langlands-classification) ·
[Induced Weyl argument](RationalInducedWeylConjugacyProof.md#representation-theoretic-dependencies)

## Sources

Anne-Marie Aubert, *Dualité dans le groupe de Grothendieck de la catégorie
des représentations lisses de longueur finie d'un groupe réductif
p-adique* (`aubert-1995-duality`), Corollaire 3.9(c), printed p. 2189,
deduces the isomorphism using the involutivity of Théorème 1.7(3),
printed pp. 2181–2183. The class formula and support argument here
use the corrected complex and its terminal cokernel from the erratum
(`aubert-1996-duality-erratum`), printed pp. 4687–4690.
