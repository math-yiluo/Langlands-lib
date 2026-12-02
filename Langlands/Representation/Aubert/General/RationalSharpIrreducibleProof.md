# Irreducibility of the actual Aubert terminal cokernel

`Langlands.Aubert.General.RationalPointFamily.rationalSharpIrreducible`
has type `RationalSharpIrreducibleStatement.{u, v}`. For every object
`E` in the actual cuspidal series of `L_I`, the smooth representation
`StandardComplex.sharpObject … E I` is irreducible, including nonzero.
It is the cokernel at degree `|S| − |I|` of the actual normalized
induction–Jacquet complex.

The theorem proves the whole proposition with independent field and
coefficient universes `u` and `v`. The group is `RationalPoint k G.X`
with `pointTopology`, and the carriers have universe `max (u + 1) v`.
The hypotheses are those of the target for the actual maximal split
torus, generic cocharacter, simple-root labels and standard point
families. The scope includes positive characteristic, nonsplit and
non-quasisplit groups, and the empty simple-root type.
[Target](RationalSharpConsequenceTargets.md)

## Proof

The final application is `rationalSharpIrreducibleStatement_of_inputs`.
Its five arguments are proved as follows.

| Input | Proof |
| --- | --- |
| Finite-length preservation by normalized dynamic induction | `Langlands.Aubert.General.dynamicInductionFiniteLength.{u, max (u + 1) v}` |
| Finite-length preservation by normalized dynamic Jacquet restriction | `Langlands.Aubert.General.dynamicJacquetFiniteLength.{u, max (u + 1) v}` |
| Compatibility `D_G i_I = i_I D_{L_I}` on exact K₀ | `rationalInductionCompatibility_of_expansion_and_inducedWeyl` applied to `rationalGeometricK0Expansion` and `rationalInducedK0WeylConjugacy` |
| Involutivity `D_G² = id` on exact K₀ | `rationalInvolutivityStatement_of_inductionCompatibility` applied to that compatibility |
| The signed class formula on the actual support category | `rationalSharpClassFormulaReduction` applied to `rationalCorrectedGradedVanishing`, `rationalSupportCategoryInductionJacquet`, `rationalSupportCategoryExactnessDetection` and `rationalSupportCategoryJacquetVanishing` |

For compatibility, the geometric-lemma expansion is combined with
induction in stages and Weyl transport of each fine induced term.
`pointSourceInducedGeometricTermK0_eq` gives the term comparison and
`inductionCompatibility_of_geometricExpansion` performs the finite
signed-intersection sum. Involutivity uses
`rationalInvolutivityStatement_of_reductions` with
`GroupScheme.standardLeviIntersection`, `rationalLeviFiniteLengthStatement`,
`rationalTermTransitivity`, and `rationalTopTerm`. The signed double
sum collapses by `sum_neg_one_pow_smul_sum_leviIndex`. The top term is
the identity, including in relative rank zero.
[Induction compatibility](RationalInductionK0Assembly.md) ·
[Involutivity](RationalTermTransitivityProof.md)

For the class formula, `rationalSharpClassFormulaReduction` invokes
`rationalSharpClassFormula_of_open`. It uses the corrected graded
transitions `rationalCorrectedGradedTransitionStatement` and
`GroupScheme.rationalBruhat` along with the four given inputs.
`rationalIsExactBeforeTerminal_of_inputs` gives exactness in the
degrees strictly before `|S| − |I|`. Association preserves the number
of labels, so support Jacquet vanishing makes the terms above this degree
zero. `SharpClassFormula.class_formula_of_exact` computes the Euler
sum in exact K₀ and gives `D_G [Y] = (−1)^|I| [Y#]` on the actual support
category for finite-length `Y` and `Y#`. Here every class is obtained
from an actual smooth representation. At degree zero the incoming
image is zero and the cokernel is the degree-zero term.
[Class formula assembly](RationalSharpClassFormulaInputs.md) ·
[Exact Euler identity](SharpClassFormulaReduction.md)

The closer derives finite length of the actual terminal cokernel from
`inductionJacquet_hasFiniteLength` and
`sharpFiniteLengthTarget_of_inductionJacquet`. It obtains the required
rational normalizer and centralizer comparisons by `rationalWeylComparison`,
and uses `rootAssociation_one` for association at the identity.
`standard_induction_preservesFiniteLength`,
`standard_jacquet_preservesFiniteLength`, and
`rationalLeviFiniteLengthStatement` turn dynamic preservation into
preservation on the actual standard families.

For the length argument, put `F = (−1)^|I| D_G`. The class formula gives
`F [Y] = [Y#]` on the relevant support category. For an irreducible
object in that category, `[Y]` has length one and `F² = id`, so `[Y#]`
is nonzero and has length at least one. This argument proves the
nonzero lower bound in
`one_le_compositionLength_of_ne_zero`. It extends to
`compositionLength [A] ≤ compositionLength (F [A])` for a finite-length
support object by `compositionLength_le_of_irreducible`, using its
actual composition series and closure of support under subquotients.

The cuspidal-series witness embeds `E` as a subquotient `S/T` of
`X = i_I σ` for an irreducible Levi-cuspidal `σ`. The support predicate
contains `X` and both complementary pieces `T` and `X/S`.
`leviAlternatingOperator_cuspidal` together with induction compatibility
gives `F [X] = [X]` by `alternatingOperator_cuspidalInduction`.
For `[X] = [T] + [E] + [X/S]`, additivity of `F` and the bounds on both
complementary pieces then give `compositionLength (F [E]) ≤ 1`. The
lower bound gives equality. `compositionLength_ofRepresentation_eq_one_iff`
converts it to irreducibility of the actual cokernel.
[Length argument](SharpIrreducibleReduction.md)

## Transitive representation-theoretic dependencies

**Geometric lemma.** The proof of compatibility uses
`rationalGeometricK0Expansion`, the signed-operator input giving
`r_I i_J` as the sum of actual normalized geometric terms on the
whole exact K₀ group. Its proof uses
`rationalGeometricK0Expansion_of_standardParabolicPoints`,
`geometricK0Expansion_of_points_of_balance` and the normalization
identity `geometricEpsilon_mul_eq_one`. It uses closed-subgroup Mackey
filtration and exact localization to identify the grades on the
standard families, then takes classes.
[Geometric K₀ expansion](RationalGeometricK0Expansion.md)

The finite-length and signed class-formula arguments also use an
actual filtration. `rationalSupercuspidalInductionFiniteLength` and
the cuspidal extraction in the support proofs reach
`exists_pointInducedJacquetGeometricFiltration` and
`pointInducedJacquetGeometricFiltration_of_leviWeyl`. For the literal
standard rational-point families these yield a finite filtration of
`r_J i_I σ` on smooth objects with grades at the minimal Weyl
double-coset representatives. `jacquetSupportGeometricTermIso`
identifies each grade with the actual normalized geometric term,
using the support filtration and the Haar balance. The corrected
complex uses in addition the one-orbit comparison
`CorrectedFiltration.stepGradedMap` from
`rationalCorrectedGradedTransitionStatement`. Its orbit restriction
and quotient integral `CorrectedFiltration.orbitJacquetMap` give the
transition on each surviving minimal two-sided cell with its
semidirect and quotient-measure data.
[Actual Jacquet filtration](RationalInducedJacquetGeometricFiltration.md) ·
[Surviving graded transitions](RationalCorrectedGradedTransitionProof.md)

For the Weyl identity, the generic same-Levi isomorphism uses
`RepresentedParabolic.representedGeometricLemma` on the actual
represented parabolic pairs. It supplies the finite filtration with
normalized intersection terms on the full smooth categories.
`leviJacquetInductionSupercuspidalFiltration` is its same-Levi
supercuspidal specialization with normalizer conjugates as grades.
The existence of an irreducible induced twist uses these filtrations
in the exclusion and persistence of quotient exponents. The nonzero
intertwiner also uses the identity grade `pqSupportGraded` of
the represented Jacquet module of an induction from the other
parabolic with the same Levi.
[Generic comparison and exact K₀](RationalInducedWeylConjugacyProof.md#representation-theoretic-dependencies)

**Character independence.** The Weyl comparison extends equality of
actual distributions from a principal open of twists, through
continuity on the full unramified torus, to the trivial twist. It
then uses `Langlands.Character.exactK0CharacterRealization` and
`Langlands.Character.exactK0CharacterInjectivity`. Realization uses
`Langlands.Character.distributionShortExactAdditivity` for actual
short exact sequences of admissible objects. Injectivity uses
`Langlands.Character.finiteFamilyLinearIndependence` for the
distributions of a finite family of pairwise inequivalent irreducible
admissible smooth complex representations of a locally profinite
group with regular left Haar measure. The exact K₀ comparison
applies that result to actual ambient rational points through the
finite-length admissibility proof and
`Langlands.SmoothRep.irreducibleGrothendieckStatement`. It works
on the full integral group. The trace independence within the Hecke
corner is `Langlands.FiniteSimpleTrace.eq_zero_of_sum_trace_eq_zero`
for finite-dimensional, pairwise inequivalent simple modules.
[Finite-family independence](../../Character/FiniteFamilyProof.md) ·
[Exact K₀ character comparison](RationalLeviInductionK0Comparison.md)

The proof also uses independence for algebraic characters and weights.
The inducing-exponent argument uses `generalizedWeightSpace_independent`
for distinct generalized eigencharacters of the split component on a
Jacquet module. The algebraic-group and Galois-descent arguments behind
support detection and association use `linearIndependent_monoidHom`
for multiplicative homomorphisms to a domain, the corresponding
`linearIndependent_algHom_toLinearMap` and `linearIndependent_toLinearMap`,
and `Langlands.GroupScheme.CharacterUnits.linearIndependent_unit` for
rational characters as units of a coordinate algebra. Their precise
algebraic uses are recorded in the dependency accounts of support
exactness detection and cuspidal support association.
[Exactness detection](RationalSupportCategoryExactnessDetection.md#transitive-dependencies-on-classification-character-independence-the-geometric-lemma-and-adjointness) ·
[Cuspidal support association](RationalCuspidalSupportAssociationProof.md)

**Adjointness.** `Langlands.Aubert.General.FirstAdjointness.equiv`
is the normalized equivalence `Hom_G(X,i_P σ) ≃ Hom_M(r_P X,σ)`
for a locally compact nonarchimedean group, an actual semidirect
decomposition and a closed radical of unimodular modulus. It applies
to all smooth objects at independent carrier universes. The
finite-length branch uses it through
`CuspidalEmbedding.adjointOfJacquetMap` for the cuspidal embedding
and `hom_eq_zero_of_isCuspidalFor_of_induction` in supercuspidal
induction. The support branch uses it in
`JacquetCommonConstituent.of_nontrivial_jacquet` and
`supportCategoryInductionJacquet_of_decomposition_and_splitting`.
`RepresentedParabolic.leviFrobeniusReciprocity` and
`RepresentedParabolic.leviFirstAdjointnessAdjunction` transport the
usual first adjunction to the actual represented Levi points. They
are used in the induced-twist existence, openness and nonzero
intertwiner arguments.
[First adjointness](FirstAdjointness.md) ·
[Induced twist dependencies](../../Families/InducedTwistIrreducibilityProof.md#representation-theoretic-dependencies)

`RepresentedParabolic.leviSecondAdjointness` is used in the Weyl
branch through `inducedTwistQuotientPersistence_of_statements`.
It gives `i_P ⊣ r_{\bar P}` on all smooth complex objects at carrier
universe `max u v`, for opposite represented parabolics whose Levi
embeddings coincide and whose point intersection is that Levi. The
persistence proof uses it on the starting opposite pair to put the
inducing object into the Jacquet module of a nonzero quotient, and
uses the represented adjunction at each rank-one wall to transport
the exponent. [Second adjointness](../../Exponents/LeviSecondAdjointnessProof.md)

**Langlands classification.** The proof uses the cuspidal embedding
theorems `exists_cuspidal_embedding_in_levi` and
`RepresentedParabolic.leviCuspidalEmbedding` for irreducible smooth
objects and the actual normalized inductions from their cuspidal data.
The Weyl branch uses `restrictedCorootChamber_nonempty`,
`leviUnramifiedRealPart_positiveCharacter`,
`GeometricLemmaIntersectionDatum.exists_untwisted_sourceJacquetExponent_of_twisted_piece`,
and `nontrivial_leviInduction` from modules supporting Langlands
classification. Their uses are, respectively, real chamber
nonemptiness, realization of an unramified parameter, transport of
Jacquet exponents, and nonzero induction. The finite-length branches
use `FiniteLengthAssembly.finiteLength_comp_surjective_iff` for
arbitrary surjective group transport and generic actual subquotient
lemmas. These support the argument without a classification by
Langlands quotients.
[Dynamic induction](DynamicInductionFiniteLength.md) ·
[Dynamic Jacquet restriction](DynamicJacquetFiniteLengthProof.md#dependencies-on-classification-modules)

## Sources

Anne-Marie Aubert, `aubert-1995-duality`, Corollaire 3.9(b) and its proof,
printed p. 2189, gives the length argument. The class-formula input
uses the corrected support construction in `aubert-1996-duality-erratum`,
printed pp. 4687–4690, and the two-sided correction in
`ban-jantzen-2016-duality`, §4, printed pp. 160–162. The operator identities
are Aubert's Théorème 1.7(2) and (3), printed pp. 2181–2183.
