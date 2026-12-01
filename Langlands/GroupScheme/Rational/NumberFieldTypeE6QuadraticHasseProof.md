# The Hasse kernel of simply connected groups of type E₆ on totally complex quadratic covers

Module: `Langlands.GroupScheme.Rational.NumberFieldTypeE6QuadraticHasseProof`.

`Langlands.GroupScheme.numberFieldTypeE6QuadraticHasse` proves
`Langlands.GroupScheme.NumberFieldTypeE6QuadraticHasseStatement.{u}` (module
[`Rational.NumberFieldTypeE6HasseReduction`](NumberFieldTypeE6HasseReduction.md)) in every
universe `u`, with exactly the hypotheses of that statement:

```lean
theorem numberFieldTypeE6QuadraticHasse : NumberFieldTypeE6QuadraticHasseStatement.{u}
```

Let `F` be a number field and `G` an affine, locally finite-type, simply connected,
absolutely almost-simple group over `F` with Tits index data `d` and a numbering `e` of its
vertices whose Cartan matrix is `CartanMatrix.E 6`. Let `E/F` be a Galois extension of degree
`2` with `E` a totally complex number field. Then every cocycle `ξ` of `G` on
`GaloisCocycle.cover F E` that is locally trivial at every place of `F` is trivial. The
statement covers inner and outer forms.

## Proof

The proof composes results of the Library and adds no further argument.

`numberFieldTypeE6QuadraticHasse_of_minimalParabolicLevi` (module
[`Rational.NumberFieldTypeE6QuadraticLeviReduction`](NumberFieldTypeE6QuadraticLeviReduction.md))
derives the target from three statements. Each is supplied by a theorem of the Library:

1. `NumberFieldTotallyComplexTypeE6DistinguishedVerticesStatement` is proved by
   `numberFieldTotallyComplexTypeE6DistinguishedVertices` (module
   [`Rational.NumberFieldTypeE6DistinguishedVerticesProof`](NumberFieldTypeE6DistinguishedVerticesProof.md)).
   Over a totally complex number field, the vertices `α₂` and `α₄` of every Tits index of a
   simply connected absolutely almost-simple group of type `E₆` are distinguished.
2. `NumberFieldQuadraticOppositeMinimalParabolicLeviStatement` is proved by
   `numberFieldQuadraticOppositeMinimalParabolicLevi` (module
   [`Rational.NumberFieldQuadraticOppositeMinimalParabolicLeviProof`](NumberFieldQuadraticOppositeMinimalParabolicLeviProof.md)).
   For a semisimple group over `F` and a totally imaginary quadratic Galois extension `E/F`,
   it gives a closed subgroup `t : C ⟶ G` over `F` with `C_E` the Levi subgroup `P ∩ σ(P)` of
   a minimal parabolic subgroup `P` of `G_E`. Every cocycle trivial at the real places is
   cohomologous to the image of a cocycle of `C` that is also trivial at the real places.
3. `NumberFieldTypeE6QuadraticLeviHasseStatement` is the value of
   `numberFieldTypeE6QuadraticLeviHasse_of_centralProduct` (module
   [`Rational.NumberFieldTypeE6QuadraticCentralProduct`](NumberFieldTypeE6QuadraticCentralProduct.md))
   at two theorems:
   - `numberFieldTypeE6QuadraticLeviCentralProduct` (module
     [`Rational.NumberFieldTypeE6QuadraticCentralProductProof`](NumberFieldTypeE6QuadraticCentralProductProof.md)),
     which proves `NumberFieldTypeE6QuadraticLeviCentralProductStatement`. The subgroup `t`
     factors through a group `D` over `F`. `D` receives a central isogeny from a finite
     product of Weil restrictions of simply connected absolutely almost-simple groups of type
     `A₂`, and the kernel points of this isogeny have cube one.
   - `numberFieldOuterTypeAHasse` (module
     [`Rational.NumberFieldOuterTypeAHasseProof`](NumberFieldOuterTypeAHasseProof.md)),
     which proves `NumberFieldOuterTypeAHasseStatement`. This is the Hasse principle on finite
     Galois covers for simply connected absolutely almost-simple groups of outer type `A`.

   Under the hypotheses of the statement, a cocycle `δ` of `C` on `Spec E → Spec F` trivial
   at the real places has trivial image `δ.map t` in `G`.

The assembly theorem argues as follows. `G` is semisimple, so step 2 gives `t : C ⟶ G` and
a cocycle `δ` of `C` with `δ.map t` cohomologous to `ξ`. `G_E` is simply connected and
absolutely almost-simple and `E` is totally complex, so step 1 gives the index hypothesis of
step 3 for every Tits index of `G_E`. Step 3 makes `δ.map t` trivial, so `ξ` is trivial.

## Source

V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory* (1994), registered as
`platonov-rapinchuk-1994-algebraic-groups-number-theory` with SHA-256
`c333b953ca0ace6306663f648cd853a75da55023bf873e0ef2688d997216717f`, §6.8, "Groups of type
¹E₆" and "Groups of type ²E₆", printed pp. 382–385. The book reduces a cocycle on a totally
imaginary quadratic extension to the Levi subgroup of a parabolic subgroup of type
`Π ∖ {α₂, α₄}` (Lemmas 6.17′ and 6.28′, p. 383). It then proves triviality through the
central product `D = H · B` and Lemma 6.33 (pp. 384–385). The three steps above are the
Library's form of this argument. Step 2 uses a minimal parabolic subgroup. The book uses
`Π ∖ {α₂, α₄}` instead, and the Markdown of
[`Rational.NumberFieldTypeE6QuadraticLeviReduction`](NumberFieldTypeE6QuadraticLeviReduction.md)
explains how one recovers it from the other. Step 1 excludes the outer indices by a Tits
obstruction instead of the book's Theorem 6.20, as explained in the Markdown of
[`Rational.NumberFieldTypeE6DistinguishedVerticesProof`](NumberFieldTypeE6DistinguishedVerticesProof.md).

## Imports

- `Langlands.GroupScheme.Rational.NumberFieldTypeE6DistinguishedVerticesProof`
- `Langlands.GroupScheme.Rational.NumberFieldQuadraticOppositeMinimalParabolicLeviProof`
- `Langlands.GroupScheme.Rational.NumberFieldTypeE6QuadraticCentralProductProof`
- `Langlands.GroupScheme.Rational.NumberFieldOuterTypeAHasseProof`

The assembly theorem `numberFieldTypeE6QuadraticHasse_of_minimalParabolicLevi` and the target
statement reach this module through these imports.
