# The Hasse kernel of simply connected groups of type E₆ over number fields

Module: `Langlands.GroupScheme.Rational.NumberFieldTypeE6HasseProof`.

`Langlands.GroupScheme.numberFieldTypeE6Hasse` proves
`Langlands.GroupScheme.NumberFieldTypeE6HasseStatement.{u}` (module
[`Rational.NumberFieldHasseKernelTypeReduction`](NumberFieldHasseKernelTypeReduction.md)) in
every universe `u`, with exactly the hypotheses of that statement:

```lean
theorem numberFieldTypeE6Hasse : NumberFieldTypeE6HasseStatement.{u}
```

Let `F` be a number field and `G` an affine, locally finite-type, simply connected,
absolutely almost-simple group over `F` with Tits index data `d` and a numbering `e` of its
simple vertices whose Cartan matrix is `CartanMatrix.E 6`. Nothing is assumed about the star
action, so inner forms (`¹E₆`) and outer forms (`²E₆`) are both covered. Then for every finite
Galois extension `L/F`, every cocycle `ξ` of `G` on `GaloisCocycle.cover F L` that is locally
trivial at every place of `F` (archimedean places included) is trivial.

## Proof

The proof composes three theorems of the Library and adds no further argument:

```lean
numberFieldTypeE6Hasse_of_totallyComplex_quadratic
  numberFieldTotallyComplexTypeE6Vanishing numberFieldTypeE6QuadraticHasse
```

- `numberFieldTypeE6Hasse_of_totallyComplex_quadratic` (module
  [`Rational.NumberFieldTypeE6HasseReduction`](NumberFieldTypeE6HasseReduction.md)) derives
  `NumberFieldTypeE6HasseStatement` from two statements of that module. If `F` is totally
  complex, the first statement applies to `ξ` directly. Otherwise `-1` is not a square in `F`,
  and `E = F(√-1)`, taken inside the separable closure of `F`, is a totally complex quadratic
  Galois extension of `F`. By the first statement over `E`, the base change of `ξ` to `E` is
  trivial, and inflation–restriction
  (`Cocycle.isTrivial_of_baseChange_isTrivial_of_kernel`, module
  [`Rational.NumberFieldHasseInflation`](NumberFieldHasseInflation.md)) with the second
  statement for `E/F` makes `ξ` trivial.
- `numberFieldTotallyComplexTypeE6Vanishing` (module
  [`Rational.NumberFieldTotallyComplexTypeE6VanishingProof`](NumberFieldTotallyComplexTypeE6VanishingProof.md))
  proves the first statement, `NumberFieldTotallyComplexTypeE6VanishingStatement`: over a
  totally complex number field every cocycle of such a group on a finite Galois cover is
  trivial, with no local hypothesis.
- `numberFieldTypeE6QuadraticHasse` (module
  [`Rational.NumberFieldTypeE6QuadraticHasseProof`](NumberFieldTypeE6QuadraticHasseProof.md))
  proves the second statement, `NumberFieldTypeE6QuadraticHasseStatement`: for a quadratic
  Galois extension `E/F` with `E` totally complex, every locally trivial cocycle on `E/F` is
  trivial.

## Source

V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory* (1994), registered as
`platonov-rapinchuk-1994-algebraic-groups-number-theory`, Theorem 6.6 (printed p. 286) for
groups of type `E₆`, proved in §6.8 following Harder (1966). On printed pp. 382–383 ("Groups
of type ¹E₆") and p. 385 ("Groups of type ²E₆") the book shows `H¹(K, G) = 1` over a totally
imaginary number field `K`. On printed pp. 383–385 it deduces the Hasse principle over an
arbitrary number field `K`: a class in the kernel of localization becomes trivial over
`K(√-1)`, and Lemmas 6.17′, 6.28′ and 6.33 make it trivial. The Lean proof follows this
two-step structure. The Markdown of the three modules above compares each step with the book.

## Imports

- `Langlands.GroupScheme.Rational.NumberFieldTotallyComplexTypeE6VanishingProof`
- `Langlands.GroupScheme.Rational.NumberFieldTypeE6QuadraticHasseProof`

The target statement, the reduction theorem
`numberFieldTypeE6Hasse_of_totallyComplex_quadratic` and the inflation lemma reach this
module through these imports.
