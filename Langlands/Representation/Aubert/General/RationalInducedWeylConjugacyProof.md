# Weyl conjugacy of normalized induction on exact K₀

The module `Langlands.Representation.Aubert.General.RationalInducedWeylConjugacyProof`
proves `Langlands.Aubert.General.RationalPointFamily.rationalInducedK0WeylConjugacy`
with type `RationalInducedK0WeylConjugacyStatement.{u, v}`. For the actual
standard families on `RationalPoint k G.X` with topology `pointTopology`,
it gives the equality of integer-linear maps `i_J ∘ Ad(n) = i_I` for
every normalizer point `n` with
`x ∈ levi i ν J ↔ n⁻¹ * x * n ∈ levi i ν I`. Here `Ad(n)` is the
inverse-conjugation pullback. The Grothendieck groups impose the relations
of all actual short exact sequences of finite-length objects.

The field and coefficient universes `u` and `v` are independent. The
exact K₀ identity uses representations at carrier universe
`max (u + 1) v`. All the binders of the target are retained, including the
standard-cocharacter, topology, compact-limit and functor-preservation
hypotheses. The proof covers all characteristics, nonsplit and
non-quasisplit groups, and the empty simple-root type.
[Target and normalization](RationalInducedWeylConjugacyTarget.md)

## Proof

1. `rationalSameLeviGenericInductionIrreducibility` proves
   `RationalSameLeviGenericInductionIrreducibilityStatement.{u, v}` using
   `rationalSameLeviGenericInductionIrreducibility_of_inputs` and the
   proofs `Renard.AlgebraicFamily.inducedIrreducibilityOpen` and
   `Renard.AlgebraicFamily.irreducibleInducedTwistExistence`. For any
   irreducible admissible `σ` of the literal standard Levi `L_J`, apply
   existence and openness to the represented parabolics `P_J` and
   `g P_I g⁻¹`. They are given the same source Levi scheme by the
   conjugation witness on points and the isomorphism of Levi schemes
   from `exists_iso_comp_innerIso_of_pointImage`. The proof transports
   both inductions and the unramified coordinates to their literal
   forms and multiplies the two nonzero polynomials. On its principal
   open both twisted inductions are irreducible.
   [Represented-to-point comparison](RationalSameLeviGenericIrreducibilityReduction.md)
2. `rationalSameLeviGenericInductionIso` proves
   `RationalSameLeviGenericInductionIsoStatement.{u, v}`.
   `rationalSameLeviGenericInductionIso_of_irreducibility` intersects
   the locus from step 1 with the principal open from
   `rationalSameLeviGenericNonzeroIntertwiner` and uses
   `SmoothRep.nonempty_iso_of_isIrreducible_of_ne_zero`. It supplies an
   isomorphism of the two actual induced twists for every character of
   the common open.
   [Generic intertwiner and Schur's lemma](RationalSameLeviGenericIsoFromIrreducibilityProof.md)
3. `rationalInducedK0WeylConjugacy_of_genericIso` applies the
   isomorphism in step 2 at carrier universe `max (u + 1) v`.
   The same universe is used for
   `rationalPointsFiniteLengthAdmissible` on the ambient group and
   `dynamicLeviFiniteLengthAdmissible` on the Levi. The composite
   `exists_principalOpen_subset_comparisonLocus_of_genericIso` converts
   isomorphism to distribution equality and extends the comparison to
   every finite-length inducing object using the irreducible generators
   of exact K₀ and products of nonzero polynomials.
   `inductionK0_comp_conjugationK0_of_rationalPrincipalOpen` extends the
   distribution equality by continuity on the dense principal open,
   evaluates at the trivial twist, and uses character injectivity to
   give the class identity. `inductionConjugationIso` identifies
   induction from the conjugate parabolic with the transported inducing
   object, in the direction specified by the membership witness.
   [Exact K₀ reduction](RationalInducedWeylGenericIsoReduction.md)

## Representation-theoretic dependencies

**Distribution characters.** The character step uses
`Langlands.Character.exactK0CharacterRealization` and
`Langlands.Character.distributionShortExactAdditivity` for the
integer-linear map on exact K₀. The trace distribution of the middle
term of an actual short exact sequence of admissible smooth complex
objects is the sum of those of the ends. For a locally profinite group
with regular left Haar measure,
`Langlands.Character.exactK0CharacterInjectivity` proves injectivity
when every finite-length smooth object at the indicated carrier
universe is admissible. It uses
`Langlands.SmoothRep.irreducibleGrothendieckStatement`, the identification
of exact K₀ with the free abelian group on irreducible classes, and
`Langlands.Character.finiteFamilyLinearIndependence`, the complex linear
independence of the distribution characters of a finite family of
pairwise inequivalent irreducible admissible smooth objects. The
independence proof reduces their values to traces on a common Hecke
corner and uses `Langlands.FiniteSimpleTrace.eq_zero_of_sum_trace_eq_zero`
for finite-dimensional, pairwise inequivalent simple modules. Thus the
source of independence is the actual distribution character on the
ambient group and applies to all its finite-length classes, including
virtual differences. The continuity step uses
`continuous_normalizedUnramifiedInductionDistribution` for each test
function and `dense_leviUnramifiedPrincipalOpen` for each nonzero
polynomial on the full Levi unramified torus.
[Character independence](../../Character/FiniteFamilyProof.md) ·
[Injectivity on exact K₀](../../Character/ExactK0InjectivityProof.md)

**Geometric lemma and adjointness.** The proof of irreducibility on the
common locus uses the actual represented geometric lemma,
`Langlands.Aubert.General.RepresentedParabolic.representedGeometricLemma`,
for arbitrary represented rational parabolic pairs. Its same-Levi
supercuspidal specialization `leviJacquetInductionSupercuspidalFiltration`
identifies the graded pieces with normalizer conjugates. The arbitrary
irreducible existence argument also uses the full self-Jacquet
filtration for exclusion and the same-Levi supercuspidal filtration in
persistence. It uses first adjointness (`FirstAdjointness.equiv` and its
represented forms `leviFrobeniusReciprocity`, `leviFirstAdjointnessAdjunction`)
and uses `leviSecondAdjointness` to move quotient exponents from the
opposite parabolic across the wall Levi pairs. The latter is the
adjunction `i_P ⊣ r_{\bar P}` on the whole smooth category at carrier
universe `max u v`, for opposite represented parabolics with the same
embedded Levi and pointwise intersection that Levi.
[Induced twist dependencies](../../Families/InducedTwistIrreducibilityProof.md#representation-theoretic-dependencies)

The nonzero-intertwiner argument has a further geometric use in
`RepresentedParabolic.exists_pointSeparations_isPQRegular`.
There `representedGeometricLemma` supplies the double-coset
representatives and intersection terms for the two represented
parabolics sharing the Levi. `pqSupportGraded` gives the identity
grade of the actual support filtration of `r_Q i_P`. Its quotient map
from the boundary support piece is nonzero for the nonzero inducing
object. `pqRegularIntertwiningRestrictionEquiv` uses
`leviFrobeniusReciprocity` to identify a morphism `i_P σ → i_Q σ` with
one `r_Q i_P σ → σ`, and uses `PQ`-regularity to restrict to the
boundary support piece. The underlying first adjointness is the
unrestricted smooth intertwiner equivalence with closed radical and
unimodular radical modulus in `FirstAdjointness.equiv`. These conditions
are derived for the represented groups.
[Regular intertwiner](RepresentedSameLeviRegularIntertwiner.md)

**Classification.** The generic comparison uses actual cuspidal
embeddings through `leviCuspidalEmbedding`, root chamber and exponent
calculations in the induced-twist proof, and the coroot face existence
in the regularity argument. In particular
`GeometricLemmaIntersectionDatum.exists_untwisted_sourceJacquetExponent_of_twisted_piece`
transfers a twisted piece's generalized eigencharacter back to an
untwisted source Jacquet module on the relevant split component, and
`nontrivial_leviInduction` supplies nonzero induction of a nonzero
representation. These declarations are used at their represented
parabolic scope. The proof of the induced identity requires no
classification by Langlands quotients.

## Source

Anne-Marie Aubert (1995), `aubert-1995-duality`, equation (1.2), printed
p. 2181, and D. Ban and C. Jantzen (2016), `ban-jantzen-2016-duality`,
Proposition 4.1(3), printed p. 158. The implemented argument uses the
generic induced isomorphism and density of unramified principal opens,
followed by the actual character comparison. It uses Bernstein and
Zelevinsky (1976), `bernstein-zelevinsky-1976-representations-gln`,
Proposition 2.19, for the character-independence step as proved in
the Library for locally profinite groups.
