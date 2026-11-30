# Proof of canonical Sharp support retention

Module `Langlands.Representation.Aubert.General.CanonicalRationalSharpSupportRetentionProof`,
namespace `Langlands.Aubert.General.RationalPointFamily`.

```lean
theorem canonicalRationalSharpSupportRetention :
  CanonicalRationalSharpSupportRetentionStatement.{u, v}
```

The type of the theorem is the entire published proposition
`Langlands.Aubert.General.RationalPointFamily.CanonicalRationalSharpSupportRetentionStatement.{u, v}`
of the module `Langlands.Representation.Aubert.General.CanonicalRationalComplexTargets`,
at the independent universe parameters `u` and `v`. The theorem has no
hypotheses of its own. It uses only the axioms `propext`, `Classical.choice`
and `Quot.sound`.
[Statement](CanonicalRationalComplexTargets.md)
[Generic target](SharpConsequenceStatements.md)

## What is proved

The proposition quantifies over every field `k : Type u` with `Field`,
`ValuativeRel`, `TopologicalSpace` and `IsNonarchimedeanLocalField`, so
positive characteristic is included, and over every connected reductive group
scheme `G` over `Spec k` (`hG`), including nonsplit and non-quasi-split groups.
It also quantifies over every maximal split torus `i : T.toGrp ⟶ G` (`hi`),
every generic cocharacter `ν` (`hν`) and every linear order on the actual simple
relative roots `SimpleRoot i ν`. The group is the literal rational-point group
`RationalPoint k G.X` with the canonical evaluation topology `pointTopology`.
Its local compactness, nonarchimedean-group and Hausdorff instances are the
published ones installed by the statement itself. No topology or structural
premise is quantified. The subgroup families are `parabolic i ν`, `levi i ν`
and `unipotent i ν`, with the canonical structural data of the statement:
`standardCocharacter`, `standardParabolicOrder`, `standardLeviIntersection`,
`relativeRootSystem k G hG T i hi`, the canonical point normalizer and
centralizer comparisons, and the canonical closedness of the unipotent radicals
and Levis. The relation on root subsets is the canonical `rootAssociation`.
Empty simple-root sets and relative rank zero are included.

The conclusion is `SharpSupportRetentionTarget.{u, u, max (u + 1) v}` for these
data: for every standard `I` and every smooth complex representation `E` of
`RationalPoint k G.X`, with carrier in `Type (max (u + 1) v)`, that lies in the
actual support category `Alg({I})` (`IsInSupportCategory`), the actual terminal
cokernel `E# = StandardComplex.sharpObject … E I` lies again in `Alg({I})`.
`E` is an arbitrary smooth representation: no finite-length, admissibility,
finite-generation or irreducibility premise is added.

## Proof

The proof is a single term:

```lean
canonicalRationalSharpSupportRetentionReduction.{u, v}
  CuspidalSupport.rationalWholeCuspidalCategoryDecomposition.{u, max (u + 1) v}
```

- `canonicalRationalSharpSupportRetentionReduction` (module
  `CanonicalRationalSharpSupportRetentionReductionProof`) proves
  `CanonicalRationalSharpSupportRetentionReductionStatement.{u, v}`, that is,
  `CuspidalSupport.RationalWholeCuspidalCategoryDecompositionStatement.{u, max (u + 1) v} →
  CanonicalRationalSharpSupportRetentionStatement.{u, v}`. The statement is in
  the module `CanonicalRationalSharpReductionStatements`.
  [Reduction](CanonicalRationalSharpSupportRetentionReductionProof.md)
- `Langlands.CuspidalSupport.rationalWholeCuspidalCategoryDecomposition`
  (module `Langlands.Representation.CuspidalSupport.RationalWholeCuspidalDecompositionProof`)
  proves `RationalWholeCuspidalCategoryDecompositionStatement.{uF, uV}` at
  independent field and carrier universes `uF` and `uV`, without hypotheses.
  This is the first decomposition of Renard, Théorème VI.3.5: every smooth
  complex representation of `G(F)` is the coproduct of a part all of whose
  actual subquotients are cuspidal and a part with no nonzero cuspidal actual
  subquotient.
  [Whole-category decomposition](../../CuspidalSupport/RationalWholeCuspidalDecompositionProof.md)

The universe arguments are passed explicitly. The decomposition is used at
field universe `u` and carrier universe `max (u + 1) v`, which is the carrier
universe of the conclusion and exactly the universe of the reduction's
hypothesis, so no universe is lowered or raised.

## Declaration-level dependencies

The reduction applies its one hypothesis `hwhole` through the following
published declarations. All are in `Langlands/Representation/Aubert/General/`
except `rationalLeviJacquetCuspidalRemainderSplitting_of_wholeStatement`,
which is in `Langlands/Representation/CuspidalSupport/`.

1. `rationalCuspidalExtractionInputs_of_wholeStatement` (module
   `RationalLeviInductionExclusionFromWhole`) gives
   `RationalCuspidalExtractionInputsStatement.{u, v}`. Its geometric
   filtration part is the unconditional
   `exists_pointInducedJacquetGeometricFiltration`; its proper-standard
   exclusion part, `pointLeviStandardInductionCuspidalExclusion_of_wholeStatement`,
   comes from `hwhole`.
   `rationalCuspidalJacquetFactorExtraction_of_inputs` (module
   `RationalCuspidalExtractionInputs`) then gives
   `RationalCuspidalJacquetFactorExtractionStatement.{u, v}`.
2. `rationalCuspidalSupportAssociation_of_cuspidalJacquetFactorExtraction`
   (module `RationalCuspidalSupportAssociationReduction`) gives
   `RationalCuspidalSupportAssociationStatement.{u, v}`, the association of
   cuspidal supports (Renard, Théorème VI.5.4, (iv) ⇒ (i)).
3. `rationalSupportCategoryDecomposition_of_wholeStatement` (module
   `RationalSupportCategoryDecompositionFromWhole`) gives
   `RationalSupportCategoryDecompositionStatement.{u, v}` (Renard VI.7.2,
   grouped by association classes).
   `rationalLeviJacquetCuspidalRemainderSplitting_of_wholeStatement`
   at `.{u, max (u + 1) v}` (module
   `Langlands.Representation.CuspidalSupport.RationalCuspidalInducedEmbeddingFromWhole`)
   gives the splitting of every actual standard Jacquet module into a
   cuspidal part and a remainder over the literal Levi.
   `rationalSupportCategoryInductionJacquet_of_decomposition_splitting_and_association`
   (module `SupportCategoryInductionJacquetReduction`) combines these two
   results with step 2 into `RationalSupportCategoryInductionJacquetStatement.{u, v}`:
   `Alg({I})` is stable under every actual composite `i_K r_K` of normalized
   Jacquet restriction and normalized induction. In its proof, compactness of
   the quotients `P_K \ G` comes from the proved
   `Langlands.BruhatTits.dynamicParabolicQuotientCompact` through
   `compactSpace_leftQuotient_parabolic`. Unimodularity of the standard
   unipotent radicals comes from
   `standardUnipotent_isUnimodular_of_standardCocharacterStatement`.
4. `rationalSharpSupportRetention_of_inductionJacquet` (module
   `SharpSupportRetentionReduction`) gives
   `RationalSharpSupportRetentionStatement.{u, v}` by the generic
   `sharpSupportRetention_of_supportCategoryInductionJacquet`. Take the
   terminal degree `|S| - |I|`. The coordinate projections
   `StandardComplex.degreeProjection` of the degree object onto its terms
   `i_{S \ s} r_{S \ s}(E)` are jointly injective
   (`StandardComplex.degreeProjection_jointlyInjective`), and every term lies
   in `Alg({I})` by step 3. So `IsInSupportCategory.of_jointlyInjective` puts
   the degree object in `Alg({I})`. `E#` is an actual quotient of the degree
   object, and `IsInSupportCategory.of_isQuotient` puts `E#` in `Alg({I})`.
   No finite length is used.
5. `canonicalRationalSharpSupportRetention_of_rational` (module
   `CanonicalRationalComplexTargetBridgesProof`) specializes the rational
   target to the canonical data of the statement: `pointTopology` with its
   published instances, `standardCocharacter`, `standardParabolicOrder`,
   `standardLeviIntersection`, `relativeRootSystem k G hG T i hi`, the
   canonical normalizer and centralizer comparisons, the canonical
   closedness proofs and
   `standardUnipotent_isLimitOfCompactSubgroups_of_standardCocharacterStatement`.

The proof of `rationalWholeCuspidalCategoryDecomposition` applies
`Langlands.CuspidalSupport.rationalWholeCuspidalCategoryDecomposition_of_fixedStrata_of_comparison`
(module `Langlands.Representation.CuspidalSupport.RationalWholeCuspidalComponents`)
to three inputs:

- condition (KF), `Langlands.CuspidalSupport.rationalNormKernelFixedLevelFiniteness`
  (module `Langlands.Representation.CuspidalSupport.RationalNormKernelFixedLevelFinitenessProof`);
- the special-vertex inputs
  `Langlands.CuspidalSupport.rationalSpecialVertexCompactInputs_of_jointBasis`
  applied to `Langlands.BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence`;
- both directions of Renard VI.2.1,
  `Langlands.Aubert.General.RationalPointFamily.rationalCompactRestrictionCuspidal`
  and `Langlands.Aubert.General.rationalCuspidalCompactRestriction`.

The Markdown of that proof module records these results and their scopes.

Every module named here is in the Library, checked at commit
`e85e36c7b9615ffc5c2bbf2c69bb6db093b34fd3`. Against it the module compiles
with no errors and no warnings.

## Source

The support category `Alg({I})` is defined in the 1996 erratum of A.-M.
Aubert to *Dualité dans le groupe de Grothendieck de la catégorie des
représentations lisses de longueur finie d'un groupe réductif p-adique*
(Trans. Amer. Math. Soc. 347 (1995)), printed p. 4687, and `E#` is formed on
it in Remarques (1), printed p. 4690. Retention of the support type is not a
numbered claim of the sources. It is the derived obligation needed to iterate
`#` on `Alg({I})`, as in Aubert (1995), Corollaire 3.9, printed p. 2189. The input decomposition is David Renard,
*Représentations des groupes réductifs p-adiques*, French edition dated
9 July 2026, Théorème VI.3.5, printed pp. 146–147 / PDF pp. 152–153
(`renard-2026-representations-groupes-reductifs-padiques`). The statement
modules `CanonicalRationalComplexTargets`,
`CanonicalRationalSharpReductionStatements` and
`RationalWholeCuspidalDecompositionStatement` give the full readings and
source locations. This module adds no new translation of a source claim.
