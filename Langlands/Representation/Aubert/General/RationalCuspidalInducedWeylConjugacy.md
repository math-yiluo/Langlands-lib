# Induced conjugacy at an irreducible cuspidal class

`Langlands.CuspidalSupport.inductionK0_conjugationK0_of_isLeviCuspidal`
compares normalized inductions from two actual standard Levis \(L_J\)
and \(L_B\) in a `BernsteinStandardFamily`. Suppose the rational point
\(g\) conjugates the literal point subgroup of \(L_J\) onto that of
\(L_B\). For a finite-length irreducible representation \(\sigma\) of
\(L_J\) with vanishing proper standard Jacquet modules inside \(L_J\), the
theorem gives

\[
 [i_B({}^{g}\sigma)] = [i_J\sigma]
 \quad\text{in } K_0(G),
 \qquad {}^{g}\sigma(b)=\sigma(g^{-1}bg).
\]

Both induction maps are the actual normalized maps on the exact
finite-length Grothendieck group. The equality is evaluated at the class
of \(\sigma\), with the ambient `ParabolicFiniteLength` data for the
standard family.

This is the irreducible cuspidal instance of Aubert's identity (1.2),
printed p. 2181 of *Dualité dans le groupe de Grothendieck de la catégorie
des représentations lisses de longueur finie d'un groupe réductif
p-adique*, Trans. Amer. Math. Soc. 347 (1995), 2179–2189. The source is
`aubert-1995-duality`, SHA256
`57af9c46769f6edd8e142ddaf465e89acfa2f2147db222d26879a28a06df9693`,
PDF p. 3. The ingredient used to prove the equality is implication
(i) ⇒ (iii) of Renard, *Représentations des groupes réductifs p-adiques*,
French edition of 9 July 2026, VI.5.4, printed pp. 173–175, PDF
pp. 179–181. The source is
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.

## Proof

1. `leviSchemeIsoOfConj` and `leviSchemeIsoOfConj_hom_comp` lift the
   membership comparison on rational points to a scheme isomorphism
   \(\phi:L_B\simeq L_J\) over inner conjugation by \(g^{-1}\).
   `leviSchemeIso_point` evaluates the commuting square on points.
   `rationalPointIso` makes the resulting map a topological group
   isomorphism.
2. The represented source coefficient \(\rho\) is the pullback of
   \(\sigma\) along `leviRationalPointHomeomorph`. The represented target
   coefficient \(\tau\) is its further pullback along \(\phi(k)\).
   Pullback along these isomorphisms preserves irreducibility by
   `isIrreducible_comp_continuousMulEquiv_iff`.
   `bernsteinLeviRep_isSupercuspidal_of_isLeviCuspidal` promotes the
   literal standard Jacquet vanishing to vanishing for every proper
   represented parabolic. It uses `rationalLeviCuspidalityTransport` and
   `RepresentedParabolic.isSupercuspidal_of_isCuspidal`.
   `RepresentedParabolic.isSupercuspidal_pullback_of_iso` gives the same
   condition for \(\tau\).
3. The point \(g^{-1}\), the scheme isomorphism \(\phi\) and the identity
   on the common complex carrier witness association from \(\tau\) to
   \(\rho\). The implication selected from
   `RepresentedParabolic.leviSupercuspidalInductionAssociation` gives
   equality of the Jordan–Hölder factors with multiplicities for the two
   represented inductions.
4. On literal Levi subgroups, `SmoothRep.pullbackSymmIso` identifies
   the source coefficient with \(\sigma\), and `literalConjugationIso`
   identifies the target with \({}^{g}\sigma\).
   `bernsteinStandardRepresentedInductionIso` and functoriality carry these
   comparisons to the two normalized inductions. Evaluating
   `conjugationK0` and `inductionK0` on object classes reduces the claim
   to `FiniteLengthGrothendieckGroup.ofRepresentation_eq_of_haveSameJordanHolderFactors`.
   This lemma sums the irreducible factors using the exact-sequence
   relations in \(K_0\).

## Dependencies of the association theorem

The following `RepresentedParabolic` declarations are in
`Langlands.Aubert.General.RepresentedParabolic`. They occur through the
proof of `leviSupercuspidalInductionAssociation`, whose conclusion packages
finite length and four equivalent conditions. The implication used above
is obtained by projecting the association and factor-equality conditions
from this package.

- `representedGeometricLemma` gives the actual normalized parabolic
  double-coset filtration of Jacquet restriction of induction.
  `leviJacquetInductionSupercuspidalFiltration` supplies the associated-Levi
  specialization with conjugates of the inducing representation as grades.
  `leviJacquetInductionNoSupercuspidal_of_geometricLemma` uses
  `leviInductionNoSupercuspidalSubquotient` to exclude supercuspidal
  subquotients of Jacquet modules at nonconjugate Levis. The latter is
  Renard VI.5.2 for induction from any proper represented parabolic. Its
  proof uses `compactRestriction_of_isSupercuspidal`,
  `CuspidalSupport.rationalNormKernelSummandInduction_projective`,
  `isSupercuspidal_rationalNormKernelSummandInduction` and
  `hom_induction_eq_zero_of_supercuspidal`.
- `leviCuspidalEmbedding` is the cuspidal-support existence input
  (Renard VI.2.1). For an irreducible smooth representation it produces a
  nonzero supercuspidal Jacquet module, an irreducible supercuspidal
  quotient of it and an embedding into its normalized induction.
  `leviSupercuspidalInductionFiniteLength_of_geometricLemma` uses this
  detection to bound the length of supercuspidal inductions.
  `leviCommonConstituentAssociation_of_geometricLemma` uses it together
  with `leviJacquetCuspidalConstituentAssociation_of_geometricLemma` for
  the package's converse from a common constituent to association.
- `leviSupercuspidalAssociationHom_of_filtration` uses the nonzero
  Hom comparison through `leviFrobeniusReciprocity`. The comparison
  uses admissibility from
  `Langlands.Aubert.General.rationalPointsIrreducibleAdmissible_of_jacquetCartanDatum`
  and compact coefficients on the norm kernel. The other normalized
  reciprocity uses include the cuspidal embedding and the proper-induction
  exclusion above. `leviFrobeniusReciprocity` is the first adjunction for
  represented parabolics, induced from
  `Langlands.Aubert.General.FirstAdjointness.equiv` on their point images.
  The proper-induction exclusion also uses
  `Langlands.CuspidalSupport.NormalHecke.inducedHomEquiv`, the compact
  induction reciprocity for the open norm kernel.
- `leviSupercuspidalAssociationFactors_of_sameLevi` reduces associated
  data to two parabolics sharing the same Levi embedding and coefficient.
  `leviSupercuspidalSameLeviFactors_of_inputs` compares the inductions
  along a gallery for the split-component roots. The wall comparison
  `haveSameJordanHolderFactors_of_facet` uses
  `leviSupercuspidalTwoParabolicFactors_of_inputs` in the intermediate
  Levi and carries the resulting factor equality back by exact induction.

The only declarations reached in `Representation.LanglandsClassification`
are `leviInductionEquivOfEquiv`, a transport of induction under
coefficient equivalence in independent carrier universes, its topology
instance `oppositeHeadAmbientTopology`, and the generated proof
auxiliaries. The `Classification.SupercuspidalSupport` lemmas reached are
the generic subquotient and isomorphism lemmas
`SmoothRep.isSubquotient_iff_exists`, `SmoothRep.IsSubquotient.of_iso_right`,
`SmoothRep.IsSubrepresentation.isSubquotient`,
`SmoothRep.IsQuotient.isSubquotient`, `SmoothRep.hom_hom_injective` and
`SmoothRep.hom_hom_surjective`. The comparison of induced classes uses
composition-factor multiplicities. At the algebraic level,
Mathlib's `linearIndependent_monoidHom` is used in the rational-point
detection of split torus functions.
