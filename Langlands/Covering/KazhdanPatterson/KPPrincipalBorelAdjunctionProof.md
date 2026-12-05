# Borel Jacquet detection of morphisms to a genuine principal series: proof

`Langlands.KazhdanPatterson.kpPrincipalBorelAdjunction` proves
`Langlands.KazhdanPatterson.KPPrincipalBorelAdjunctionStatement` at universe
`u`, Kazhdan–Patterson Lemma I.2.7 in the normalized Jacquet convention. For an
admissible smooth complex representation \(W\) of a locally split normalized
central cover of \(\mathrm{GL}_r(F)\) by \(\mu_n(F)\), the genuine torus
induction \(\tau\) of an inducing datum \(P\) is a subrepresentation of the
normalized Borel Jacquet module \(J = r_B(W)\) exactly when there is a nonzero
equivariant map from \(W\) to the genuine principal series of \(P\).

The module has two theorems.

- `kpPrincipalBorelAdjunction_of_jacquetAdmissibility` derives
  `KPPrincipalBorelAdjunctionStatement.{u}` from
  `KPJacquetAdmissibilityStatement.{u, u}`, the admissibility of the
  normalized Jacquet modules of admissible representations of the cover
  (module `Langlands.Covering.KazhdanPatterson.KPJacquetAdmissibilityStatement`).
- `kpPrincipalBorelAdjunction` applies it to
  `Langlands.KazhdanPatterson.kpJacquetAdmissibility`
  (module `Langlands.Covering.KazhdanPatterson.KPJacquetAdmissibilityProof`),
  which proves that statement.

## Proof

1. The local splitting supplies the topology of the cover; the instances
   for local compactness, the Hausdorff property and the nonarchimedean
   property come from `LocalSplitData`. Let \(T\) be
   `kpParabolicTriple σ D hn (BlockShape.singletons r)`, the Borel triple of
   the cover, and \(J\) the normalized localization of \(W\) at the trivial
   radical character of \(T\), as in the statement. The admissibility
   statement, applied to the singleton block shape, makes \(J\) admissible.
2. The covered torus \(T.M\) is closed in the cover, hence locally compact,
   and nonarchimedean as a subgroup. Its centre has finite index by
   `finite_quotient_center_leviPreimage_singletons`
   (`TorusPreimageHeisenberg`).
3. The covered torus is of Heisenberg type
   (`isHeisenbergType_leviPreimage_singletons`), the subgroup of \(P\) is
   Lagrangian (`isLagrangian_of_isMaximalCommutative`), and the inducing
   character is injective on the coefficient image
   (`injective_comp_inclusion_range_leviCoefficientInclusion`, using that the
   coefficient character is faithful). Hence \(\tau\),
   `P.torusRepresentation.obj`, is irreducible by
   `isIrreducible_smoothInduced_lagrangian` (`HeisenbergSmoothInduction`),
   and by `smoothInduced_lagrangian_apply_of_mem_center` the centre of the
   covered torus acts on \(\tau\) through the scalars `P.centralCharacter`.
4. `CentralFiniteIndex.isSubrepresentation_iff_exists_ne_zero`
   (`Langlands.Representation.Smooth.CentralFiniteIndexOccurrence`) applies
   to the admissible \(J\) and the irreducible \(\tau\): \(\tau\) is a
   subrepresentation of \(J\) if and only if there is a nonzero morphism
   \(J \to \tau\).
5. The radical of the Borel triple is unimodular in the sense of
   `kpBorelRadical_isUnimodularModulus` (`CoverBorelGeometry`). With it,
   `normalizedInductionIso` (`ClosedSemidirectDecomposition`) identifies the
   genuine principal series of \(P\), as a smooth representation, with the
   normalized parabolic induction \(i_B(\tau)\), and
   `Aubert.General.normalizedFrobeniusEquiv` (`NormalizedFrobenius`) gives the
   complex-linear Frobenius reciprocity
   \(\operatorname{Hom}(W, i_B(\tau)) \cong \operatorname{Hom}(J, \tau)\);
   the Jacquet functor there is, by definition, the localization functor
   of the statement. A linear equivalence and composition with an
   isomorphism both preserve being nonzero, so a nonzero morphism
   \(J \to \tau\) exists exactly when a nonzero morphism from \(W\) to the
   genuine principal series exists.

## Source and route

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), Lemma I.2.7, printed p. 71 (PDF p. 38),
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770). The source
proves the lemma by citing Frobenius reciprocity, Bernstein and Zelevinsky,
*Induced representations of reductive p-adic groups I* (1977), §1.9.
Frobenius reciprocity exhibits \(\tau\) as a quotient of the Jacquet module,
while the lemma states a subrepresentation; the source leaves this
comparison implicit. The statement's page describes it through the
generalized eigenspaces of the centre of the covered torus and the
Stone–von Neumann theorem. The Lean proof uses neither: since the centre of
the covered torus has finite index and acts on \(\tau\) by scalars, the
comparison is the general averaging argument of
`Langlands.Representation.Smooth.CentralFiniteIndexOccurrence`, applied to
the finite-dimensional subrepresentations of \(J\) fixed by small compact
open central subgroups.
