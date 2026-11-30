# Finite length of the canonical actual terminal cokernel

Module `Langlands.Representation.Aubert.General.CanonicalRationalSharpFiniteLengthProof`,
namespace `Langlands.Aubert.General.RationalPointFamily`.

The theorem `canonicalRationalSharpFiniteLength` proves exactly the published
proposition `CanonicalRationalSharpFiniteLengthStatement.{u, v}`
(module `CanonicalRationalComplexTargets`, [statement](CanonicalRationalComplexTargets.md)).
It has no hypotheses.

```
theorem canonicalRationalSharpFiniteLength :
    CanonicalRationalSharpFiniteLengthStatement.{u, v}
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
nonarchimedean and Hausdorff instances that the statement installs from published
theorems. Take the finite enumeration `simpleRelativeRootFintype` of the simple
relative roots `SimpleRoot i ν` built from `relativeRootSystem`, and any linear
order on `SimpleRoot i ν`. On the canonical standard families `parabolic i ν`,
`levi i ν` and `unipotent i ν`, with the structural proofs fixed by the
statement (`standardCocharacter`, `canonicalStandardUnipotent_isClosed`,
`standardUnipotent_isUnimodular`, `standardParabolicOrder`), the theorem gives
`SharpFiniteLengthTarget.{u, u, max (u + 1) v}`. That is: for every standard
subset `I` of the simple roots and every smooth complex representation `E` of
`G(k)` with carrier in `Type (max (u + 1) v)` that has finite length, the actual
terminal cokernel `StandardComplex.sharpObject … E I`, the cokernel of the
normalized complex at removed-root degree `|S| - |I|`, has finite length.

No hypothesis restricts this scope. The group may be nonsplit, non-quasi-split
or anisotropic, and groups of relative rank zero are included. The subset `I`
may be empty, and the type `SimpleRoot i ν` may itself be empty. The
representation `E` needs no support-category, admissibility or exactness
assumption.

## The Lean proof

The proof is the term

```
canonicalRationalSharpFiniteLengthReduction.{u, v}
  dynamicInductionFiniteLength.{u, max (u + 1) v}
  dynamicJacquetFiniteLength.{u, max (u + 1) v}
```

It uses three published theorems.

1. **The reduction.** `canonicalRationalSharpFiniteLengthReduction`
   (module `CanonicalRationalSharpFiniteLengthReductionProof`) proves
   `CanonicalRationalSharpFiniteLengthReductionStatement.{u, v}`
   (module `CanonicalRationalSharpReductionStatements`), the curried implication

   ```
   DynamicInductionFiniteLengthStatement.{u, max (u + 1) v} →
     DynamicJacquetFiniteLengthStatement.{u, max (u + 1) v} →
       CanonicalRationalSharpFiniteLengthStatement.{u, v}
   ```

   Its proof introduces the canonical binders and instances, transports the two
   dynamic statements to the actual normalized induction and Jacquet functors
   of every standard subset `J`
   (`standardInductionJacquet_preservesFiniteLength_of_dynamic`, module
   `RationalStandardFiniteLength`, which identifies the standard subgroups of
   `J` with the rational points of the dynamic subgroups of a standard
   cocharacter), and composes them. `sharpFiniteLengthTarget_of_inductionJacquet`
   (module `SharpFiniteLength`) then gives finite length of each homogeneous
   degree of the complex, as a subobject of the finite product of its terms
   `i_J r_J E`, and of the terminal cokernel, as a quotient of its degree.
2. **Induction (Renard VI.6.2).** `dynamicInductionFiniteLength` (module
   `DynamicInductionFiniteLength`) proves
   `DynamicInductionFiniteLengthStatement.{u, uV}` (module
   `PrerequisiteStatements`) without hypotheses: for every nonarchimedean local
   field, connected reductive `G` and cocharacter `χ`, the actual normalized
   induction functor of `P(χ)(F) = Z(χ)(F) ⋉ U(χ)(F)` preserves finite length.
   It is used at `uV := max (u + 1) v`.
3. **Jacquet restriction (Renard VI.6.4).** `dynamicJacquetFiniteLength`
   (module `DynamicJacquetFiniteLengthProof`) proves
   `DynamicJacquetFiniteLengthStatement.{u, uV}` (module
   `PrerequisiteStatements`) without hypotheses: for the same binders, the
   actual normalized Jacquet functor to `Z(χ)(F)` preserves finite length. It is
   used at `uV := max (u + 1) v`.

The universe arguments are written explicitly. The reduction requires both
dynamic statements at carrier universe `max (u + 1) v`, and each dynamic theorem
holds at every pair of universes, so the term has type
`CanonicalRationalSharpFiniteLengthStatement.{u, v}` with no further argument.
The companion pages of the three modules above describe the proofs of steps 1
to 3.

## Dependencies

Declarations used by name in this module:
`CanonicalRationalSharpFiniteLengthStatement` (`CanonicalRationalComplexTargets`),
`canonicalRationalSharpFiniteLengthReduction`
(`CanonicalRationalSharpFiniteLengthReductionProof`),
`dynamicInductionFiniteLength` (`DynamicInductionFiniteLength`) and
`dynamicJacquetFiniteLength` (`DynamicJacquetFiniteLengthProof`). The module
imports exactly these three proof modules; the statement module is imported
through the reduction.

Through these theorems the proof depends on the following published results,
each proved in its own module: the standard-to-dynamic transport and the
finite-product and quotient argument described in step 1; for step 2, Renard
VI.5.4 (`rationalSupercuspidalInductionFiniteLength`), the irreducible case
(`dynamicIrreducibleInductionFiniteLengthReduction`), exactness of the dynamic
induction (`dynamicInductionExactness`) and the induction on length
(`SmoothRep.preservesFiniteLength_of_irreducibles`); for step 3, compactness of
`G(F)/P(χ)(F)` (`BruhatTits.dynamicParabolicQuotientCompact`), the opposite
Iwahori contraction basis (`dynamic_hasIwahoriContractionBasis`), finite length
implies admissible (`rationalPointsFiniteLengthAdmissible`) and Howe's
finite-length criterion
(`SmoothRep.rationalPointsFinitelyGeneratedAdmissibleFiniteLength`), all
assembled by `preservesFiniteLength_jacquetFunctor_of_iwahoriContraction`.
None of them is a hypothesis of the theorem.

## Sources

The target is the finite-length input needed for Aubert (1995), Corollaire
3.9 (a), printed p. 2189: the module `E#` attached to a finite-length
representation has finite length, which the class formula of Corollaire 3.9 (a)
presupposes. The two dynamic inputs formalize David Renard,
*Représentations des groupes réductifs p-adiques* (French version dated
9 July 2026), VI.6.2 (printed p. 178) and VI.6.4 (printed p. 179). This module
adds no translation of the literature; the statement's page records the source
correspondence. The target pair and every pair it imports are unchanged.
