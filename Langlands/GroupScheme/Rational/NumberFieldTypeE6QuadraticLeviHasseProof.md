# The Levi Hasse statement for type `E₆` on quadratic covers

Module: `Langlands.GroupScheme.Rational.NumberFieldTypeE6QuadraticLeviHasseProof`.

The theorem `Langlands.GroupScheme.numberFieldTypeE6QuadraticLeviHasse` proves
`Langlands.GroupScheme.NumberFieldTypeE6QuadraticLeviHasseStatement.{u}`
([`Rational.NumberFieldTypeE6QuadraticLeviReduction`](NumberFieldTypeE6QuadraticLeviReduction.md))
in every universe `u`, with exactly the hypotheses of that statement:

```lean
theorem numberFieldTypeE6QuadraticLeviHasse :
    NumberFieldTypeE6QuadraticLeviHasseStatement.{u}
```

Let `G` be an affine, locally finite-type, simply connected, absolutely almost-simple group of
type `E₆` (inner or outer) over a number field `F`, with actual Tits index data numbered by
`CartanMatrix.E 6`. Let `E/F` be a finite Galois extension such that the vertices numbered `1`
and `3` (Bourbaki's `α₂` and `α₄`) of every `E₆`-numbered actual Tits index of `G_E` are
distinguished, and let `t : C ⟶ G` satisfy `IsQuadraticOppositeMinimalParabolicLevi E t`, so
that `[E : F] = 2` and `C_E = P ∩ σ(P)` is a Levi subgroup of a minimal parabolic subgroup `P`
of `G_E`. Then every cocycle `δ` of `C` on the cover `Spec E → Spec F` whose pullback to the
full base-changed cover at every real place of `F` is trivial has trivial image `δ.map t` in
`G`.

**Source.** V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory* (1994),
registered as `platonov-rapinchuk-1994-algebraic-groups-number-theory`, §6.8, Lemma 6.33 and
the construction preceding it, printed pp. 383–385. The Markdown of the statement module
compares the statement with the source.

## The proof

The proof is a single application of `numberFieldTypeE6QuadraticLeviHasse_of_centralProduct`
([`Rational.NumberFieldTypeE6QuadraticCentralProduct`](NumberFieldTypeE6QuadraticCentralProduct.md)),
which derives the target from two statements. Each is supplied by a theorem proving it in
universe `u`:

| Input statement | Theorem | Module |
| --- | --- | --- |
| `NumberFieldTypeE6QuadraticLeviCentralProductStatement` | `numberFieldTypeE6QuadraticLeviCentralProduct` | [`Rational.NumberFieldTypeE6QuadraticCentralProductProof`](NumberFieldTypeE6QuadraticCentralProductProof.md) |
| `NumberFieldOuterTypeAHasseStatement` | `numberFieldOuterTypeAHasse` | [`Rational.NumberFieldOuterTypeAHasseProof`](NumberFieldOuterTypeAHasseProof.md) |

The two inputs play the following roles in the reduction:

1. **Central `A₂` product.** Under the hypotheses of the target,
   `numberFieldTypeE6QuadraticLeviCentralProduct` gives a factorization of `t` as
   `C ⟶ D ⟶ G` through an affine group `D` over `F`. It also gives a central isogeny
   `X ⟶ D` from a simply connected group `X`, whose kernel points over fields have cube one.
   Here `X` is a finite product of Weil restrictions of simply connected absolutely
   almost-simple groups of type `A₂`. This is the source's central product `H × B → D = HB`
   with `D ⊇ C₁ ⊇ C`.
2. **Cohomological argument.** `TypeA2CentralIsogenyFactorization.isTrivial_map`, with
   `[E : F] = 2` from `IsQuadraticOppositeMinimalParabolicLevi`, makes `δ.map t` trivial.
   The image `ξ = δ.map leviMap` of `δ` in `D` need not lift pointwise to `X`. Instead,
   `IsCentralIsogeny.exists_cohomologous_map_of_cube_kernel` gives a cocycle `ζ` of `X` on
   the same quadratic cover such that `ξ` is cohomologous to `ζ.map isogeny`; this is a lift
   up to cohomology, as in the source's lifting of `H¹` classes. The cocycle `ζ` is trivial at
   the real places, hence locally trivial at every place since `X` is simply connected. The
   Hasse principle for the type `A₂` Weil product then makes `ζ` trivial. Hence `ζ.map isogeny`
   is trivial, so is the cohomologous cocycle `ξ`, and so is its image `δ.map t` in `G`, by the
   factorization `C ⟶ D ⟶ G` of `t`. In the Hasse principle for the Weil product, the
   outer forms among the factors use `numberFieldOuterTypeAHasse`. The inner forms are handled
   inside `Cocycle.isTrivial_of_locallyTrivial_typeA` by
   `numberFieldInnerTypeASimplyConnectedGaloisHasseKernel_of_reducedNormLocality` with
   `CentralSimple.numberFieldReducedNormLocality`. The Markdown of
   [`Rational.NumberFieldTypeE6QuadraticCentralProduct`](NumberFieldTypeE6QuadraticCentralProduct.md),
   section "The reduction theorem", describes these steps.

The theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Imports

- [`Rational.NumberFieldTypeE6QuadraticCentralProduct`](NumberFieldTypeE6QuadraticCentralProduct.md),
  for `numberFieldTypeE6QuadraticLeviHasse_of_centralProduct` and, through its imports, the
  target statement.
- [`Rational.NumberFieldTypeE6QuadraticCentralProductProof`](NumberFieldTypeE6QuadraticCentralProductProof.md),
  for `numberFieldTypeE6QuadraticLeviCentralProduct`.
- [`Rational.NumberFieldOuterTypeAHasseProof`](NumberFieldOuterTypeAHasseProof.md), for
  `numberFieldOuterTypeAHasse`.
