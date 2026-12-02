# Rational rank-one self-association

The theorem `Langlands.Aubert.General.RationalPointFamily.rationalRankOneSelfAssociation`
has the unapplied type `RationalRankOneSelfAssociationStatement.{u, v}`. Its field
universe `u` and parameter `v` are independent. The inducing representations
have carriers in `Type (max (u + 1) v)`. [Published target](RationalCorollaryTargets.md)

For a connected reductive group scheme over a nonarchimedean local field, let
`J = Finset.univ.erase α` index a maximal standard Levi `L_J`. For an irreducible
finite-length smooth complex representation of `L_J` satisfying
`IsCorollaryLeviCuspidal`, reducibility of its normalized induction gives
`associatedSubset actual J = J`. Moreover, for every point `n` of the torus
normalizer whose class modulo the full point centralizer is `longestRep actual J`,
and every ambient point `x`, it gives

```text
x ∈ L_J ↔ n * x * n⁻¹ ∈ L_J.
```

The statement uses the canonical evaluation topology `pointTopology`, the
literal labels `SimpleRoot i ν` of the actual maximal split torus and generic
cocharacter, and the actual standard parabolic, Levi and radical point
families. The Coxeter system and its root-length, positive-simple-reflection,
Levi Weyl, minimality and associated-subset comparisons are the ones in the
target. The scope includes positive characteristic and nonsplit and
non-quasisplit groups. An empty simple-root type gives no witness of
`IsMaximalStandard`.

## Proof

The Lean term applies
`rationalRankOneSelfAssociation_of_maximalLeviSupercuspidalReducibility.{u, v}`
to `RepresentedParabolic.maximalLeviSupercuspidalReducibility.{u, max (u + 1) v}`.
The first theorem converts Renard VII.1.3 to the rational rank-one proposition.
The second supplies the full represented VII.1.3 at the carrier universe of
the target. [Rational bridge](RationalRankOneMaximalLeviBridge.md) ·
[Maximal-Levi reducibility](../../Exponents/MaximalLeviSupercuspidalReducibilityProof.md)

1. In `exists_torusNormalizer_of_maximalLeviSupercuspidalReducibility`,
   `standardParabolic_isMaximal` gives maximality among actual rational
   parabolics. The comparison
   `isSupercuspidal_pullback_of_isCorollaryLeviCuspidal` uses
   `rationalLeviCuspidalityTransport` and
   `RepresentedParabolic.isSupercuspidal_of_isCuspidal` to transport the
   restricted standard Jacquet-vanishing condition to all proper actual
   parabolics of the Levi scheme. The same pullback along
   `leviRationalPointHomeomorph` preserves irreducibility. The lemma
   `leviInduction_isIrreducible_iff_standard` transports reducibility to the
   represented functor `leviInductionFunctor`. [Rational bridge](RationalRankOneMaximalLeviBridge.md)
2. VII.1.3 yields a point `g` outside the Levi point image and an automorphism
   of the Levi that realizes conjugation by `g`. In
   `exists_torusNormalizer_of_standardLeviNormalizer`,
   `GroupScheme.smoothMaximalSplitTorusConjugacy` inside the Levi gives
   a correction `m ∈ L_J`, so `g⁻¹ * m` normalizes the torus point image and
   `L_J` and lies outside `L_J`. The bridge projects precisely these
   group-theoretic witnesses from VII.1.3. [Rational bridge](RationalRankOneMaximalLeviBridge.md)
3. `rationalRankOneSelfAssociation_of_normalizingWeyl` uses
   `pointCentralizer_le_levi` and the target's `actualLeviWeylIdentification`
   to put the class of `g⁻¹ * m` in the normalizer of the standard Weyl
   subgroup `W_J`, outside `W_J`. In
   `Group.RelativeWeylIndexing.associatedSubset_eq_of_normalizes_of_not_mem`,
   a minimal element of its `W_J` double coset preserves the simple generators
   of `W_J`. The inverse of that element has right ascents exactly `J` and is
   `longestRep actual J` by `longestSurvivor_proof`. This gives the subset
   equality. [Normalizer reduction](RationalRankOneNormalizingWeyl.md)
4. `rationalRankOneSelfAssociation_of_associatedSubsetEquality` uses
   `GroupScheme.standardLeviConjugationStatement_of_standardCocharacterStatement`
   and `associatedLeviConjugation_of_standard` to obtain actual Levi conjugation
   for each lift of the specified longest class. Then
   `longestLift_normalizes_of_associatedSubset_eq` rewrites the conjugate-image
   equality using `associatedSubset actual J = J` and derives the asserted
   membership equivalence for every lift. [Every-lift reduction](RationalRankOneSelfAssociationReduction.md)

## Representation-theoretic dependencies

In the following account the unqualified names belong to
`Langlands.Aubert.General.RepresentedParabolic`, except where a different
namespace is given.

- **Reducibility theorem.** `maximalLeviSupercuspidalReducibilityFromInputs`
  applies `maximalLeviSupercuspidalReducibility_of_unitary` with the ambient
  unramified twist from `maximalLeviUnitaryCentralTwist_of_parabolicDynamic`.
  The unitary case is
  `maximalLeviSupercuspidalReducibilityUnitary_of_inputs`. Its two branches
  use the endomorphism dichotomy for an admissible unitarizable induction or
  a nonzero morphism between inductions related by the square of a positive
  unramified twist. The constituent for the latter branch is supplied by
  `maximalLeviSupercuspidalUnitarizableConstituent`, which applies
  `arbitraryParabolicCasselmanSufficiency_of_jointSpecialCompactBasis` to a
  constituent with positive normalized Jacquet exponents to obtain square
  integrability modulo the centre. The theorem of admissibility,
  `Langlands.CuspidalSupport.rationalPointsIrreducibleAdmissible`, is used for
  the irreducible inducing representation and the irreducible ambient
  constituent. [Reducibility proof](../../Exponents/MaximalLeviSupercuspidalReducibilityProof.md) ·
  [Unitarizable constituent](../../Exponents/MaximalLeviUnitarizableConstituentProof.md)
- **Geometric lemma.** `representedGeometricLemma` (Renard VI.5.1) gives a
  natural filtration of `r_Q ∘ i_P` for arbitrary actual represented
  parabolics of a connected reductive group over a nonarchimedean local field.
  Its grades are indexed by actual rational double cosets and are composites
  of normalized Jacquet, conjugation transport and normalized induction.
  `maximalLeviSupercuspidalInductionEndomorphism` and
  `maximalLeviSupercuspidalInductionHom` use its self-Jacquet specialization
  `Q = P`. The constituent proof also uses the geometric lemma in
  `maximalLeviSupercuspidalLeviPositiveConstituent_of_geometricLemma` for
  the parabolics with the inducing Levi,
  `maximalLeviSupercuspidalExponentTransfer_of_geometricLemma` to pass to
  all actual parabolics, and `maximalLeviSupercuspidalInductionLengthBound`
  to bound length by two. [Geometric lemma](../../Geometric/RepresentedGeometricLemmaProof.md) ·
  [Length bound](../../Exponents/MaximalLeviSupercuspidalLengthBoundProof.md)
- **Adjunction.** `leviFrobeniusReciprocity` (Renard III.2.5 and VI.1.2)
  transports `Langlands.Aubert.General.FirstAdjointness.equiv` to the
  represented functors. For the actual parabolic `P = MN` it gives
  `Hom_G(π, i_P σ) ≃ₗ[ℂ] Hom_M(r_P π, σ)` on smooth complex representations,
  with independent carrier universes. `endomorphismReciprocityEquiv` and
  `homReciprocityEquiv` use this equivalence for the two dichotomies. It
  also gives the embedding in `leviCuspidalEmbedding`.
  [Frobenius reciprocity](../../Exponents/LeviFrobeniusReciprocityProof.md)
- **Existence of a cuspidal datum.** `leviCuspidalEmbedding` (Renard VI.2.1)
  gives, for any irreducible smooth complex representation of the rational
  points, an irreducible supercuspidal quotient of a normalized Jacquet
  module and the corresponding embedding in normalized induction.
  `exists_conjugateLevi_supercuspidal_jacquetQuotient` uses it and
  `leviJacquetInductionNoSupercuspidal_of_geometricLemma` (VI.5.3(ii)) to
  detect each irreducible subquotient of a supercuspidal induction at a
  parabolic whose Levi is rationally conjugate to the inducing Levi. The
  represented length bound uses this detection and exactness of Jacquet
  functors. [Cuspidal embedding](../../Exponents/LeviCuspidalEmbeddingProof.md) ·
  [Jacquet detection](../../Exponents/LeviSupercuspidalInductionDetection.md)
- **Cuspidal splitting.** The same length bound uses
  `representedCuspidalRemainderSplitting` (the objectwise part of Renard
  VI.3.5) and
  `leviInductionNoSupercuspidalSubquotient_of_cuspidalRemainderSplitting`
  (VI.5.2) for the exclusion used in VI.5.3(ii).
  `representedCuspidalRemainderSplitting_of_fixedLevelFiniteness` constructs
  the splitting on arbitrary smooth complex representations from the
  range and kernel of the compact projector on the rational norm kernel.
  The summands are a supercuspidal representation and a representation
  with no nonzero supercuspidal subquotient.
  [Represented splitting](../../Exponents/RepresentedCuspidalRemainderSplittingProof.md)

Following declaration types and values reaches unitary transport from
`Langlands.Representation.Classification.Essential` and actual-subquotient
lemmas from `Langlands.Representation.Classification.SupercuspidalSupport`.
The dependency counts for Langlands classification, Harish-Chandra character
independence and second adjointness theorems are all zero. The kernel axiom
dependencies are `propext`, `Classical.choice` and `Quot.sound`.

## Sources

- A.-M. Aubert, *Dualité dans le groupe de Grothendieck de la catégorie des
  représentations lisses de longueur finie d'un groupe réductif p-adique*,
  Trans. Amer. Math. Soc. 347 (1995), 2179–2189. The setup and conventions
  are on printed pp. 2180–2181 and the rank-one calculation is in the proof
  of Corollary 1.10(b), printed p. 2183. Registered as `aubert-1995-duality`,
  SHA256 `57af9c46769f6edd8e142ddaf465e89acfa2f2147db222d26879a28a06df9693`.
- W. Casselman, *Introduction to the theory of admissible representations
  of p-adic reductive groups*, draft of 1 May 1995. In the irreducible
  absolutely cuspidal setting of §7.1, Theorem 7.1.4 gives irreducibility
  if the standard parabolic conjugate to the opposite of `P` differs from
  `P`. Its contrapositive gives the self-association implication. Printed
  and PDF pp. 67–68. Registered as
  `casselman-1995-admissible-representations`,
  SHA256 `78b921fc6331ad2b75389f37d15bd5ac3399e6cfc2d7555e1a4d666e0d42612a`.
- D. Renard, *Représentations des groupes réductifs p-adiques*, French
  version of 9 July 2026. VII.1.3, Theorem and proof, printed pp. 224–226,
  PDF pp. 230–232, supplies the reducibility result used in Lean. Registered
  as `renard-2026-representations-groupes-reductifs-padiques`,
  SHA256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
