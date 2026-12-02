# Irreducibility of induced unramified twists

The module `Langlands.Representation.Families.InducedTwistIrreducibilityProof`
proves three propositions in `Langlands.Renard.AlgebraicFamily`. Each has
independent field and coefficient universes `u` and `v`.

| Declaration | Published proposition |
| --- | --- |
| `inducedIrreducibilityOpen` | `InducedIrreducibilityOpenStatement.{u, v}` |
| `genericInducedIrreducibility` | `GenericInducedIrreducibilityStatement.{u, v}` |
| `irreducibleInducedTwistExistence` | `IrreducibleInducedTwistExistenceStatement.{u, v}` |

These are statements for the actual `leviInductionFunctor` of a represented
rational parabolic `P = MN` of a connected reductive group over a
nonarchimedean local field. The parameters are continuous complex characters
of `M(k)` killing the common kernel of the rational-character norms.
The first theorem gives a Zariski principal neighborhood of an irreducible
induced twist for any irreducible inducing representation. The second gives
an irreducible induction on a nonempty principal open for an irreducible
supercuspidal inducing representation. The third gives one irreducible
induced twist for every irreducible admissible inducing representation.
Each theorem keeps the topology hypotheses and parabolic data internal to
its proposition. The field can have either characteristic and the group
can have any relative rank or splitness.

## Proof

`inducedIrreducibilityOpen` applies `admissibleInducedIrreducibilityOpen`
to the represented parabolic and inducing representation in the target.
Since `hl` makes the represented Levi connected reductive,
`Langlands.CuspidalSupport.rationalPointsIrreducibleAdmissible` supplies
admissibility of its irreducible representation. The openness proof uses
`AdmissibleInducedIrreducibilityOpen.exists_uniform_subrepDetected` to fix
one compact open subgroup for all the twists. It detects nonzero
subrepresentations and the fixed vectors generate the induced
representation, so the finite coefficient family gives the polynomial
neighborhood through
`SubrepDetectionPrincipalOpen.exists_polynomial_principal_neighborhood_of_family_of_subrepDetected`.
[Admissible inducing representations](AdmissibleInducedIrreducibilityOpen.md)

`genericInducedIrreducibility` applies
`genericInducedIrreducibility_of_remainingStatements` to that openness,
`Langlands.CuspidalSupport.rationalPointsIrreducibleAdmissible`, and
`Langlands.Aubert.General.RepresentedParabolic.supercuspidalUnitaryCentralCharacterUnitarizable`.
The reduction supplies `leviInductionAdmissible`, `leviInductionUnitarizable`,
`leviJacquetInductionSupercuspidalFiltration`, `leviNormalizerFiniteQuotient`
and `leviNormalizerNormFixing`. It chooses a twist with unitary central
character and separates its central character from those of the
nonidentity normalizer pieces by a further unitary twist. The induced
representation is semisimple by `admissibleUnitarySemisimplicity`. First
adjointness bounds its endomorphism dimension by one using the geometric
filtration and the central-character separation, so the twist is irreducible.
Openness gives the nonzero polynomial.
[Generic supercuspidal reduction](RenardGenericIrreducibilityReduction.md)

`irreducibleInducedTwistExistence` applies
`irreducibleInducedTwistExistence_of_quotientExponentStatements` with
`inducedTwistQuotientExclusion` and
`inducedTwistQuotientPersistence_of_statements`. The latter receives
`genericInducedIrreducibility.{u, max u v}`,
`Langlands.Plancherel.wallUnramifiedTwistSurjectivity`,
`Langlands.GroupScheme.rationalParabolicGalleryAvoiding`, and
`Langlands.Aubert.General.RepresentedParabolic.leviSecondAdjointness`.
Exclusion separates the inducing exponent on the split component of `M`
from every nonidentity geometric piece. Persistence starts from an
opposite Jacquet module of a nonzero quotient and carries an inducing
exponent back to `P` along rank-one walls. At a character in the
intersection of the two polynomial loci a proper nonzero invariant
subspace would yield a quotient whose Jacquet module both contains and
excludes that exponent. Actual induction of the nonzero inducing
representation is nonzero by `nontrivial_leviInduction`, so the resulting
induction is irreducible.
[Exclusion](InducedTwistQuotientExclusionProof.md) ·
[Persistence](InducedTwistQuotientPersistenceReduction.md)

## Representation-theoretic dependencies

- **Geometric lemma.** `Langlands.Aubert.General.RepresentedParabolic.representedGeometricLemma`
  gives the finite natural filtration of `r_Q ∘ i_P` for arbitrary
  represented rational parabolics on the full smooth categories. Its
  grades are actual normalized inductions of conjugated normalized Jacquet
  modules for the intersection data, obtained from the support filtration.
  `inducedTwistQuotientExclusion` applies it to `Q = P` and uses the
  identity grade in the quotient argument.
  `leviJacquetInductionSupercuspidalFiltration` uses its same-Levi
  supercuspidal case. The grades of that specialization are the conjugates
  by normalizer representatives. It supplies the Jacquet filtration in
  the endomorphism bound for `genericInducedIrreducibility`, and
  `Langlands.InducedTwistPersistence.pieces_of_supercuspidal_normalizer`
  uses it to bound the possible wall constituents of the quotient
  Jacquet modules. [Represented geometric lemma](../Geometric/RepresentedGeometricLemmaProof.md)
- **First adjointness.** `Langlands.Aubert.General.FirstAdjointness.equiv`
  identifies `Hom_G(X,i_P σ)` with `Hom_M(r_P X,σ)` for actual
  normalized functors of a semidirect parabolic decomposition in a locally
  compact nonarchimedean group, with closed radical and unimodular radical
  modulus. It works for all smooth objects at independent carrier
  universes. `leviFrobeniusReciprocity` transports this equivalence to
  represented Levi points and derives the radical conditions. It is
  applied in `exists_unramifiedTwist_leviInduction_isIrreducible`,
  `exists_mem_range_jacquet_subtype_frobenius_ne_zero`, and
  `Langlands.InducedTwistPersistence.isGeneralizedEigencharacter_jacquet_of_ne_zero_induction`.
  `leviFirstAdjointnessAdjunction` is the functor adjunction on actual
  represented points at common carrier universe `max u v`, obtained by
  composing `firstAdjointnessAdjunction` with Levi-point pullback.
  `AdmissibleInducedIrreducibilityOpen.leviInduction_subrep_exists_fixed`
  uses it to obtain a surjection from the Jacquet module of a nonzero
  subrepresentation onto the irreducible inducing representation.
  [Represented Frobenius reciprocity](../Exponents/LeviFrobeniusReciprocityProof.md)
- **Second adjointness.** `Langlands.Aubert.General.RepresentedParabolic.leviSecondAdjointness`
  proves `i_P ⊣ r_{\bar P}` on the full smooth categories at carrier
  universe `max u v`. The two represented parabolics share an embedded
  Levi and their pointwise intersection is that Levi. The proof uses
  `leviSecondAdjointness_of_structure` and
  `nonempty_secondAdjunction_of_stableLift`, with the opposite subgroup
  comparison and compact compression on the actual point groups.
  Persistence uses the adjunction in
  `Langlands.InducedTwistPersistence.exists_injective_oppositeJacquet_of_quotient`
  to embed the inducing representation into the opposite Jacquet module
  of a nonzero quotient. The gallery applies it again to the opposite
  pair inside each represented wall Levi.
  [Represented second adjointness](../Exponents/LeviSecondAdjointnessProof.md)
- **Characters and classification.** The proof compares central exponents.
  In the supercuspidal case
  `rationalUnramifiedRegular_exists_unitary_finset_ne_zero` chooses one
  unitary character avoiding the finitely many nonzero regular functions
  obtained from distinct conjugated evaluations of the unitary central
  character. The exclusion branch uses `generalizedWeightSpace_independent`
  for distinct generalized weight characters of the action of the split
  component, which makes the corresponding generalized weight subspaces
  disjoint. The chamber and parameter arguments use
  `restrictedCorootChamber_nonempty`,
  `leviUnramifiedRealPart_positiveCharacter`, and
  `GeometricLemmaIntersectionDatum.exists_untwisted_sourceJacquetExponent_of_twisted_piece`.
  These concern root inequalities, positive unramified characters and
  transfer of generalized exponents across actual geometric terms.
  `nontrivial_leviInduction` supplies nonzero normalized induction of a
  nonzero smooth representation for the represented parabolic.
  `leviCuspidalEmbedding` supplies an embedding into an actual induction of
  irreducible supercuspidal data from a Levi of `M`. The argument uses
  these structural and cuspidal embedding results without a
  Langlands quotient classification or independence of distribution
  characters.

## Sources

David Renard, *Représentations des groupes réductifs p-adiques*, French
edition of 9 July 2026 (`renard-2026-representations-groupes-reductifs-padiques`),
VI.8.4 and VI.8.5, printed pp. 192–194.
Takuya Konno, *A note on the Langlands classification and irreducibility of
induced representations of p-adic groups* (2003),
`konno-2003-langlands-classification`, Theorem 4.2, pp. 402–405.
The persistence proof uses the wall argument in its paired reduction page.
The principal opens use the full unramified-character torus of the
represented Levi.
