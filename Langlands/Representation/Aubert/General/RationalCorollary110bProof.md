# Aubert's Corollary 1.10(b) on actual rational points

`Langlands.Aubert.General.RationalPointFamily.rationalCorollary110b` has type
`Langlands.Aubert.General.RationalPointFamily.RationalCorollary110bStatement.{u, v}`,
with independent universe levels `u` and `v` and representation carriers in
`Type (max (u + 1) v)`. The proposition quantifies over connected reductive
group schemes over nonarchimedean local fields of either characteristic,
including nonsplit and non-quasi-split groups. It uses `pointTopology`, an
actual maximal split torus, a generic cocharacter and the literal relative
simple-root labels `SimpleRoot i ν`. Its premises give the
standard-cocharacter and Levi-intersection comparisons, the relative root
system, closed subgroups, continuous Levi projections, compact-limit
radicals, and finite-length preservation for actual normalized induction
and Jacquet restriction. An empty simple-root type gives no index of the
required form `Finset.univ.erase α`. [Target](RationalCorollaryTargets.md)

For such a maximal standard index `J`, take an actual finite-length
irreducible representation `σ` of `L_J` satisfying `IsCorollaryLeviCuspidal`,
with reducible normalized induction. The conclusion gives irreducible
finite-length constituents `ρ₊, ρ₋` in a short exact sequence
`HasTwoConstituents` in either order. It also gives
`(-1)^|J| D_G[ρ₊] = [ρ₋]` and `(-1)^|J| D_G[ρ₋] = [ρ₊]`. The group
of classes imposes the relations of all actual short exact sequences,
including nonsplit ones. [Constituents and signs](../GeneralCorollaryTargets.md)

## Proof

The Lean term applies `rationalCorollary110bFromRankOneInputs` to
`rationalRankOneSelfAssociation`, `rationalRankOneJacquetModules` and
`rationalInducedK0WeylConjugacy`, all at `.{u, v}`. The assembly
uses `rationalWeylComparison`, `rootSpanPointCoxeterData` and
`positiveSimpleReflectionComparison_of_rootLength` to obtain the actual point
Weyl and root comparisons. The intrinsic `minimalityLengthCriterion_proof`
and `associatedSubsetLaws_proof` then supply the remaining hypotheses of the
two rank-one inputs. [Assembly](RationalCorollary110bAssembly.md)

Take a point lift `n` of `longestRep` in the actual torus-normalizer quotient
by the full point centralizer. Self-association makes `n` normalize `L_J`.
The Jacquet-pattern theorem gives the short exact sequence and identifies
`r_J ρ₊` with `σ` and `r_J ρ₋` with `Ad(n⁻¹) σ`, whose action is
`x ↦ σ(n * x * n⁻¹)`. It gives zero Jacquet objects at all other proper
standard subsets. `rationalInducedClassWeylConjugacy_of_inducedK0WeylConjugacy`
applied at `n⁻¹` identifies the induced class of the conjugate with
`[i_J σ]`. [Self-association](RationalRankOneSelfAssociationProof.md) ·
[Jacquet pattern](RationalRankOneJacquetModulesProof.md) ·
[Weyl conjugacy](RationalInducedWeylConjugacyProof.md)

`alternatingTerm_univ_eq_id` supplies the top term on each constituent.
`constituentExchange_of_jacquet_pattern` then evaluates the sum, using
`IsMaximalStandard.sign_mul` for the opposite sign at the full subset.
After multiplication by `(-1)^|J|`, the contribution at `J` is `[i_J σ]`
and the full-subset contribution at `ρ` is `-[ρ]`. The class equality
`HasTwoConstituents.class_eq` uses
`FiniteLengthGrothendieckGroup.ofRepresentation_shortExact`
to replace `[i_J σ]` by `[ρ₊] + [ρ₋]`. Subtracting the class of `ρ`
gives the other constituent for each choice of `ρ`.
[Top term](RationalEndpoint.md) · [Exact K₀ calculation](CorollaryExchangeAssembly.md)

## Representation-theoretic dependencies

**Geometric lemma.** In the Jacquet-pattern proof,
`rationalRankOneGeometricJacquet` uses
`rationalMaximalSourceGeometricFiltration` for the family of
`r_K(i_J σ)` with `J` maximal. The cuspidal extraction uses
`exists_pointInducedJacquetGeometricFiltration` for arbitrary standard
source and target on actual rational points.
`RepresentedParabolic.representedGeometricLemma` gives the natural
filtration of `r_Q ∘ i_P` with actual geometric graded functors for
arbitrary represented rational parabolic pairs. The represented
`maximalLeviSupercuspidalReducibility` used in self-association uses that
filtration in its self-Jacquet Hom calculations, exponent transfer and
length bound. The generic irreducibility argument for Weyl conjugacy
uses it in `inducedTwistQuotientExclusion` and its supercuspidal
normalizer-piece specialization
`RepresentedParabolic.leviJacquetInductionSupercuspidalFiltration`.
`RepresentedParabolic.exists_pointSeparations_isPQRegular` uses the
represented lemma for the pair with the same Levi in constructing the
generically nonzero intertwiner.
[Rational filtration](RationalInducedJacquetGeometricFiltration.md) ·
[Rank-one geometric step](RationalRankOneGeometricJacquetProof.md) ·
[Represented filtration](../../Geometric/RepresentedGeometricLemmaProof.md) ·
[Induced twists](../../Families/InducedTwistIrreducibilityProof.md) ·
[Regular intertwiner](RepresentedSameLeviRegularIntertwiner.md)

**Adjointness.** `Langlands.Aubert.General.FirstAdjointness.equiv` gives
`Hom_G(X, i_P σ) ≃ Hom_M(r_P X, σ)` for actual normalized
functors with a closed radical of unimodular modulus. The Jacquet
extraction applies it inside the detected Jacquet Levi `L_I`.
In `pointLeviStandardInductionCuspidalExclusion_of_specialVertexInputs`,
`hom_eq_zero_of_isCuspidalFor_of_induction` gives Hom vanishing from
cuspidal objects of `L_I` into normalized inductions from proper standard
parabolics of `L_I`. Compact restriction turns this vanishing into
exclusion of irreducible cuspidal subquotients of those inductions.
In the self-association input, `RepresentedParabolic.leviFrobeniusReciprocity`
provides the Hom comparisons for an actual represented parabolic and the
adjunction step in `RepresentedParabolic.leviCuspidalEmbedding`.
In the Weyl input it gives the generic intertwiner comparison and, with
`RepresentedParabolic.leviFirstAdjointnessAdjunction`, is used for
generic irreducibility. `RepresentedParabolic.leviSecondAdjointness`
gives `i_P ⊣ r_{\bar P}` on the smooth categories for opposite
represented parabolics with a common embedded Levi. The Weyl input uses
this adjunction in `inducedTwistQuotientPersistence_of_statements` to pass
from an induced quotient to its opposite Jacquet module and carry an
exponent across the wall Levi pairs.
[First adjointness](FirstAdjointness.md) ·
[Proper-induction exclusion](RationalCuspidalExtractionFromSpecialVertex.md) ·
[Represented reciprocity](../../Exponents/LeviFrobeniusReciprocityProof.md) ·
[Second adjointness](../../Exponents/LeviSecondAdjointnessProof.md)

**Cuspidal support.** For an irreducible subquotient `D` of `i_J σ`,
`rationalMaximalCuspidalJacquetDetectionFromExtraction` uses
`exists_irreducible_cuspidal_jacquet_subquotient` to find a standard index
`I` for which `r_I D` is nonzero and has an irreducible inside-Levi
cuspidal subquotient `τ`. The theorem `rationalCuspidalJacquetFactorExtraction`
takes `τ` as input and applies the consequences of Renard VI.5.3(ii)–(iii)
on actual standard rational points. It gives a conjugate of `σ`
isomorphic to `τ` and a root association between `J` and `I`. The detection
proof uses `rootAssociation_isMaximalStandard` to infer that `I` is
maximal proper, yielding the maximal Jacquet detection used in the
Jacquet-pattern theorem. This follows the opening step of Renard's proof
of VI.5.4. [Cuspidal Jacquet subquotient](RationalCuspidalJacquetSubquotient.md) ·
[Rational extraction](RationalCuspidalJacquetFactorProof.md) ·
[Maximal detection](RationalMaximalCuspidalDetectionProof.md)

The self-association and Weyl inputs use `RepresentedParabolic.leviCuspidalEmbedding`
(Renard VI.2.1) to obtain, for an irreducible smooth object, an irreducible
supercuspidal quotient of a Jacquet module and an embedding into its normalized
induction. The length bound used in self-association applies
`RepresentedParabolic.exists_conjugateLevi_supercuspidal_jacquetQuotient`,
which detects a supercuspidal Jacquet quotient on a represented Levi
rationally conjugate to the inducing Levi. For actual represented rational
parabolic pairs `P = MN` and `Q = LU`,
`RepresentedParabolic.leviJacquetInductionNoSupercuspidal_of_geometricLemma`
supplies Renard VI.5.3(ii). When `M` and `L` are nonconjugate under `G(k)`,
the Jacquet module `r_Q(i_P ρ)` of a supercuspidal induction has no irreducible
supercuspidal subquotient. The length-bound argument obtains this result
from `RepresentedParabolic.representedGeometricLemma` and the
proper-induction exclusion of Renard VI.5.2, supplied by
`RepresentedParabolic.leviInductionNoSupercuspidalSubquotient_of_cuspidalRemainderSplitting`
with `RepresentedParabolic.representedCuspidalRemainderSplitting`, the
objectwise splitting on smooth objects of Renard VI.3.5.
[Represented embedding](../../Exponents/LeviCuspidalEmbeddingProof.md) ·
[Represented detection](../../Exponents/LeviSupercuspidalInductionDetection.md) ·
[Jacquet exclusion](../../Exponents/LeviJacquetNonSupercuspidalReduction.md) ·
[Cuspidal splitting](../../Exponents/RepresentedCuspidalRemainderSplittingProof.md)

**Character independence.** The induced Weyl equality uses
`rationalSameLeviGenericInductionIso` on a principal open of the
unramified-character torus. It extends equality of distributions to the
trivial twist by continuity and density.
`Langlands.Character.exactK0CharacterRealization` and
`Langlands.Character.distributionShortExactAdditivity` give the
character map on finite-length classes, using
`rationalPointsFiniteLengthAdmissible` on the ambient group.
`dynamicLeviFiniteLengthAdmissible` supplies admissible inducing objects
for the principal-open comparison. `Langlands.Character.exactK0CharacterInjectivity`
uses `Langlands.SmoothRep.irreducibleGrothendieckStatement` and
`Langlands.Character.finiteFamilyLinearIndependence` for the distribution
characters of pairwise inequivalent irreducible admissible smooth
complex objects on a locally profinite group. It therefore recovers
equality in exact K₀ at the trivial twist.
[Induced Weyl proof](RationalInducedWeylConjugacyProof.md) ·
[Character injectivity](../../Character/ExactK0InjectivityProof.md)

The argument is independent of the Langlands quotient classification and
of Aubert's Proposition 3.2.

## Source

A.-M. Aubert, *Dualité dans le groupe de Grothendieck de la catégorie des
représentations lisses de longueur finie d'un groupe réductif p-adique*,
Trans. Amer. Math. Soc. 347 (1995), 2179–2189, Corollaire 1.10(b) and proof,
printed p. 2183, and equation (1.2), printed p. 2181.
Registered as `aubert-1995-duality`, SHA256
`57af9c46769f6edd8e142ddaf465e89acfa2f2147db222d26879a28a06df9693`.
Aubert cites Casselman §7.1 for the rank-one Jacquet pattern. The
implemented proof uses the actual rational-point theorems above to supply
that pattern, the self-association and induced class equality.

David Renard, *Représentations des groupes réductifs p-adiques*, French
version of 9 July 2026, the lemma of VI.5.2 and VI.5.3(ii)–(iii), printed
p. 173, and the opening proof of VI.5.4, printed p. 174.
Registered as `renard-2026-representations-groupes-reductifs-padiques`,
SHA256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
