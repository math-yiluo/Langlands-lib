# Aubert Corollary 1.10(a) on actual rational points

`Langlands.Aubert.General.RationalPointFamily.rationalCorollary110aStatement_proof`
has type `RationalCorollary110aStatement.{u, v}` from
[`RationalCorollaryTargets`](RationalCorollaryTargets.md). It proves

\[
 D_G[i_J\sigma] = (-1)^{|J|}[i_J\sigma]
\]

in the exact finite-length Grothendieck group. The whole proposition
quantifies every standard subset \(J\), including the empty subset and
the case of an empty simple-root type. It keeps both universes `u`, `v`,
carriers in `Type (max (u + 1) v)`, and every premise of the target over
the actual standard subgroup families. These include the literal
`SimpleRoot i ν` labels and the canonical evaluation topology
`pointTopology`, over all nonarchimedean local fields and all connected
reductive groups, including positive characteristic, nonsplit groups
and non-quasisplit groups.

The source is Aubert, *Dualité dans le groupe de Grothendieck de la
catégorie des représentations lisses de longueur finie d'un groupe
réductif p-adique*, Trans. Amer. Math. Soc. 347 (1995), 2179–2189,
Corollary 1.10(a) and its proof, printed p. 2183, PDF p. 5. The source is
`aubert-1995-duality`, SHA256
`57af9c46769f6edd8e142ddaf465e89acfa2f2147db222d26879a28a06df9693`.
Aubert applies Theorem 1.7 to the induction of an irreducible cuspidal
representation, using the cuspidality convention and unadjusted sign of
Definition 1.5 and Theorem 1.7(4), printed pp. 2181–2182, PDF pp. 3–4.
Here the induction compatibility of Theorem 1.7(2) is evaluated at
\([\sigma]\). The source's induced-irreducibility premise is introduced
in the theorem. The equality of finite-length classes uses
irreducibility of \(\sigma\) for the cuspidal comparison.

## Proof

1. `rationalWeylComparison` and `rootSpanPointCoxeterData` compare the
   actual point normalizer quotient and its simple reflections with the
   relative root data. `positiveSimpleReflectionComparison_of_rootLength`
   and `pointSourceIntersectionIdentities` give the standard source and
   target intersection data for each minimal representative.
2. `standardParabolicFiniteLength` packages the ambient premises with
   exactness. Inside each standard Levi, `continuous_standardLeviProjection`
   and `isLimitOfCompactSubgroups_subgroupOf` give the topology inputs.
   The induction part of `rationalLeviFiniteLengthStatement` and
   `standardLeviJacquet_preservesFiniteLength` give the two finite-length
   inputs. `standardLeviParabolicFiniteLength` supplies the associated
   exactness using those data and the target's closedness premises.
3. `rationalGeometricK0Expansion` gives the geometric sum for \(r_I i_J\).
   `pointSourceInducedGeometricTermK0_apply_eq` identifies its term for a
   lift \(n\) of a minimal representative \(w\), after induction from
   \(L_I\), with the corresponding source alternating term at
   \([\sigma]\). It rewrites the geometric term by
   `geometricTermK0_eq_standard_of_pointSource` and uses
   `standardInductionStagesIso` on both sides. The underlying map
   identities are `inductionK0_comp_leviInductionK0` and
   `inductionK0_comp_restrictedInductionK0`. After these identifications,
   the Weyl comparison concerns only the transported Jacquet class of
   \(\sigma\) at `intersectionLeviIndex cs I J w`.
4. `inductionK0_jacquetClass_conjugation_of_isCorollaryLeviCuspidal`
   proves this comparison. At a proper index the target's
   `IsCorollaryLeviCuspidal` condition gives a zero Jacquet object, hence
   class zero by `class_eq_zero_of_isZero`. At the full index,
   `CuspidalEmbedding.leviIndex_univ` identifies the Levis and
   `leviFullJacquetIso` identifies the transported Jacquet representation
   with the transport of \(\sigma\) by the identity. The two successive
   transports combine by `conjugationFunctorCompIsoApp`.
   The [cuspidal conjugacy lemma](RationalCuspidalInducedWeylConjugacy.md)
   applied with \(n\cdot 1\) and with \(1\) identifies the two induced
   classes with \([i_J\sigma]\).
5. `inductionCompatibility_apply_of_geometricExpansion` uses
   `alternatingOperator_comp_induction_eq_geometricSum` and replaces each
   induced geometric term by its source term from steps 3–4.
   `Group.RelativeWeylIndexing.signedIntersectionSum_eq_sum_subtype`
   reindexes and adds the signed intersection contributions, giving
   \(D_G i_J[\sigma] = i_J D_{L_J}[\sigma]\).
   `leviAlternatingOperator_ofObject_of_isCorollaryLeviCuspidal` computes
   \(D_{L_J}[\sigma]=(-1)^{|J|}[\sigma]\). Integer-linearity of the
   induction map gives the displayed formula.

## Representation-theoretic dependencies

- **Geometric lemma.** `rationalGeometricK0Expansion` is the published
  normalized expansion on exact \(K_0\) for the actual rational-point
  families. Its proof calls
  `rationalGeometricK0Expansion_of_standardParabolicPoints`,
  `geometricK0Expansion_of_points_of_balance` and
  `geometricEpsilon_mul_eq_one` in `RationalPointFamily`, with
  `Langlands.GroupScheme.standardParabolicPointsStatement_proof`.
  The filtration and its orbit comparisons use
  `Langlands.Aubert.General.jacquetSupportOrbitIso`,
  `RationalPointFamily.jacquetSupportGeometricTermIso` and
  `Langlands.SmoothRep.filtrationGrothendieckStatement`.
  The distinct geometric lemma for arbitrary represented parabolics
  also enters through the cuspidal factor comparison.
  [Rational geometric expansion](RationalGeometricK0Expansion.md)
- **Cuspidal support and first adjunction.** The induced conjugacy lemma
  uses `RepresentedParabolic.leviSupercuspidalInductionAssociation`
  (Renard VI.5.4). Its proof uses
  `RepresentedParabolic.leviCuspidalEmbedding` for cuspidal support
  existence, `RepresentedParabolic.leviCommonConstituentAssociation_of_geometricLemma`
  for association from a common constituent, and
  `RepresentedParabolic.leviFrobeniusReciprocity` for normalized
  reciprocity, through `FirstAdjointness.equiv`. The companion page
  identifies the geometric filtration, the proper-induction exclusion
  and the gallery comparison behind this application.
  [Induced conjugacy at a cuspidal class](RationalCuspidalInducedWeylConjugacy.md)
- **Inside-Levi finite length.** This branch reaches
  `Langlands.FiniteLengthAssembly.finiteLength_comp_surjective_iff`,
  `length_comp_surjective` and `finiteLength_of_surjective`, generic
  length lemmas for surjective changes of action or representation.
  `Langlands.CuspidalSupport.JacquetLength.compSubrepresentationOrderIso`
  identifies invariant-subspace lattices under a surjective change of acting
  monoid. The Jacquet finite-length argument uses
  `Langlands.Jacquet.CharacterReciprocity.evaluation`,
  `evaluation_covariance` and `evaluation_translate`, reaching
  `FirstAdjointness.evaluation` and `FirstAdjointness.evaluation_covariance`.
  These latter maps evaluate induced functions at the identity and
  establish covariance.
  [Inside-Levi finite length](RationalLeviFiniteLengthProof.md)
- **Classification and character independence.** The
  `Representation.LanglandsClassification` dependency is the coefficient
  equivalence transport described in the companion page. The class
  comparisons use Jordan–Hölder multiplicities and the geometric
  filtration. The transitive use of Dedekind's
  `linearIndependent_monoidHom` concerns algebraic functions, for example
  in `GroupScheme.splitTorus.eq_zero_of_evaluateUnits_eq_zero` via the
  rational-point comparison of the Weyl groups.
  [Induced conjugacy at a cuspidal class](RationalCuspidalInducedWeylConjugacy.md)
