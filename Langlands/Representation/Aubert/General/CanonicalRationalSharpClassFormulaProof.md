# The signed class formula for the canonical actual terminal cokernel

Module `Langlands.Representation.Aubert.General.CanonicalRationalSharpClassFormulaProof`,
namespace `Langlands.Aubert.General.RationalPointFamily`.

The theorem `canonicalRationalSharpClassFormula` proves exactly the published
proposition `CanonicalRationalSharpClassFormulaStatement.{u, v}`
(module `CanonicalRationalComplexTargets`, [statement](CanonicalRationalComplexTargets.md)).
It has no hypotheses.

```
theorem canonicalRationalSharpClassFormula :
    CanonicalRationalSharpClassFormulaStatement.{u, v}
```

The field universe `u` and the carrier parameter `v` are independent universe
parameters of the theorem. The proof uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## What is proved

Let `k : Type u` be any nonarchimedean local field, of characteristic zero or
positive characteristic. Let `G` be a connected reductive group scheme over
`Spec k` (`hG`), `i : T → G` a maximal split torus (`hi`) and `ν` a generic
cocharacter (`hν`). Give `G(k) = RationalPoint k G.X` the canonical point
topology `pointTopology`, with the affineness, smoothness, local compactness,
nonarchimedean and Hausdorff instances that the statement installs from
published theorems. Take the finite enumeration `simpleRelativeRootFintype` of
the simple relative roots `SimpleRoot i ν` built from `relativeRootSystem`, and
any linear order on `SimpleRoot i ν`. On the canonical standard families
`parabolic i ν`, `levi i ν` and `unipotent i ν`, with the structural proofs
fixed by the statement (`standardCocharacter`,
`canonicalStandardUnipotent_isClosed`, `standardUnipotent_isUnimodular`,
`standardParabolicOrder`, `canonicalStandardLevi_isClosed`,
`standardLeviIntersection`) and the root association
`rootAssociation i ν (canonicalPointNormalizerComparison hG i hi)
(canonicalPointCentralizerComparison hG i hi)`, the theorem gives
`SharpClassFormulaTarget.{u, u, max (u + 1) v}`. That is:

- for every proof `hfl : ∀ J, ParabolicFiniteLength (h J) (hclosed J)` that,
  for every standard `J`, the normalized induction and Jacquet functors of the
  standard parabolic preserve finite length and short exact sequences of
  finite-length representations, from which Aubert's unadjusted alternating
  operator `D_G = alternatingOperator … hfl` is built;
- for every standard subset `I` of the simple roots;
- for every smooth complex representation `E` of `G(k)`, with carrier in
  `Type (max (u + 1) v)`, that lies in the actual support category `Alg({I})`
  (`IsInSupportCategory`), has finite length (`hE`), and whose actual terminal
  cokernel `E# = StandardComplex.sharpObject … E I` has finite length (`hE'`);

the identity

```
D_G([E]) = (-1)^{|I|} • [E#]
```

holds in the exact finite-length Grothendieck group
`SmoothRep.FiniteLengthGrothendieckGroup`, with `[·]` given by `ofRepresentation`.

No hypothesis restricts this scope. The group may be nonsplit,
non-quasi-split or anisotropic, and groups of relative rank zero are included.
The subset `I` may be empty, and the type `SimpleRoot i ν` may itself be empty.
The only premises on `E` are membership in `Alg({I})` and the two
finite-length premises on `E` and `E#` inside `SharpClassFormulaTarget`; the
theorem has no admissibility, decomposition, vanishing or further support
premise. Since `ParabolicFiniteLength` is
a proposition, `D_G` does not depend on the proof `hfl`.

## The Lean proof

The proof is the term

```
canonicalRationalSharpClassFormulaReduction.{u, v}
  CuspidalSupport.rationalWholeCuspidalCategoryDecomposition.{u, max (u + 1) v}
  rationalCorrectedGradedVanishing.{u, v}
```

It uses three published theorems.

1. **The reduction.** `canonicalRationalSharpClassFormulaReduction`
   (module `CanonicalRationalSharpClassFormulaReductionProof`,
   [proof](CanonicalRationalSharpClassFormulaReductionProof.md)) proves
   `CanonicalRationalSharpClassFormulaReductionStatement.{u, v}`
   (module `CanonicalRationalComplexReductionStatements`), the curried
   implication

   ```
   CuspidalSupport.RationalWholeCuspidalCategoryDecompositionStatement.{u, max (u + 1) v} →
     RationalCorrectedGradedVanishingStatement.{u, v} →
       CanonicalRationalSharpClassFormulaStatement.{u, v}
   ```

   From the whole-category decomposition it derives cuspidal Jacquet-factor
   extraction, association of cuspidal supports, stability of the support
   categories under the induction–Jacquet composites, the Levi
   cuspidal/remainder splitting and exactness detection on the support
   categories; with the proved compactness of `G(k)/P(χ)(k)`
   (`BruhatTits.dynamicParabolicQuotientCompact`) and the association it
   derives Jacquet vanishing along Levi subgroups that contain no associate of
   `L_I`. `rationalSharpClassFormulaReduction` (module
   `RationalSharpClassFormulaInputs`) combines these with corrected graded
   vanishing into `RationalSharpClassFormulaStatement`: the corrected
   Theorem 3.6 makes the actual complex of `E` exact before its terminal term,
   and the finite exact Euler identity applied to its degree objects
   (`SharpClassFormula.class_formula_of_exact`) gives the signed formula, the
   terminal homology being `E#`. Finally
   `canonicalRationalSharpClassFormula_of_rational` (module
   `CanonicalRationalComplexTargetBridgesProof`) instantiates the structural
   premises of `RationalSharpClassFormulaStatement` at the canonical data.
   The reduction's page lists every step with the declarations used.
2. **Renard VI.3.5.** `CuspidalSupport.rationalWholeCuspidalCategoryDecomposition`
   (module `Langlands.Representation.CuspidalSupport.RationalWholeCuspidalDecompositionProof`,
   [proof](../../CuspidalSupport/RationalWholeCuspidalDecompositionProof.md))
   proves `RationalWholeCuspidalCategoryDecompositionStatement.{uF, uV}`
   without hypotheses: the category of smooth complex representations of the
   rational points of a connected reductive group over a nonarchimedean local
   field is the decomposition of its factor whose subquotients are all
   cuspidal and its factor without a nonzero cuspidal subquotient. It is used
   at `uF := u` and `uV := max (u + 1) v`.
3. **Corrected graded vanishing.** `rationalCorrectedGradedVanishing`
   (module `RationalCorrectedGradedVanishingProof`,
   [proof](RationalCorrectedGradedVanishingProof.md)) proves
   `RationalCorrectedGradedVanishingStatement.{u, v}` without hypotheses: for
   `E` in the actual support category of `L_I`, if the corrected support
   filtration of `r_I(E_J)` changes at a Weyl element `w`, then for every
   normalizer lift `m` of `w⁻¹` there is a standard `K ⊆ J` with
   `L_K = m⁻¹ L_I m`, that is, `x ∈ L_I ↔ m⁻¹ x m ∈ L_K` for all `x`
   (Aubert's erratum, pp. 4688–4689, with the Ban–Jantzen double-coset
   correction).

The universe arguments are written explicitly. The reduction requires the
whole-category decomposition at carrier universe `max (u + 1) v` and graded
vanishing at `{u, v}`; both theorems hold at every pair of universes, so the
term has type `CanonicalRationalSharpClassFormulaStatement.{u, v}` with no
further argument.

## Dependencies

Declarations used by name in this module:
`CanonicalRationalSharpClassFormulaStatement` (`CanonicalRationalComplexTargets`),
`canonicalRationalSharpClassFormulaReduction`
(`CanonicalRationalSharpClassFormulaReductionProof`),
`CuspidalSupport.rationalWholeCuspidalCategoryDecomposition`
(`Langlands.Representation.CuspidalSupport.RationalWholeCuspidalDecompositionProof`)
and `rationalCorrectedGradedVanishing` (`RationalCorrectedGradedVanishingProof`).
The module imports exactly these three proof modules; the statement module is
imported through the reduction.

Through these theorems the proof depends on the results described on their
pages, each proved in its own module: for step 1, the extraction, association,
induction–Jacquet stability, exactness detection and Jacquet-vanishing chain,
the conditional exactness theorem `rationalIsExactBeforeTerminal_of_inputs`,
the graded-transition theorem `rationalCorrectedGradedTransitionStatement`, the
rational Bruhat decomposition `GroupScheme.rationalBruhat` and the canonical
bridge; for step 2, condition (KF)
(`rationalNormKernelFixedLevelFiniteness`), the joint special compact basis
(`BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence`) and both
directions of Renard VI.2.1 (`rationalCuspidalCompactRestriction`,
`rationalCompactRestrictionCuspidal`); for step 3, the support-category Jacquet
vanishing `rationalSupportCategoryJacquetVanishing` (Renard VI.5.3 (i) and
VI.7.3) and the single-orbit analysis of the corrected filtration. None of them
is a hypothesis of the theorem.

## Sources

The target is Anne-Marie Aubert, « Dualité dans le groupe de Grothendieck de la
catégorie des représentations lisses de longueur finie d'un groupe réductif
p-adique », Trans. Amer. Math. Soc. 347 (1995), Corollaire 3.9 (a), printed
p. 2189 (`aubert-1995-duality`), extended from the cuspidal series `𝔈(I)` to
finite-length members of `Alg({I})` as in the 1996 erratum, printed p. 4690
(`aubert-1996-duality-erratum`); the original proof rests on Théorème 3.6, used
here in its corrected form. The whole-category decomposition formalizes David
Renard, *Représentations des groupes réductifs p-adiques* (French version
dated 9 July 2026), VI.3.5. This module adds no translation of the literature;
the statement's page records the source correspondence.
