# Base change of the end field along a finite extension of the ground field

Module `Langlands.Correspondence.Laumon.EndBaseChange`, namespace `Langlands.Henniart.Laumon`.
Let `k → k₁` be a map of fields. The module constructs base-change data for the end fields in
the sense of `IsEndGaloisBaseChange` (module `Langlands.Correspondence.Laumon.CanonicalExtension`)
and proves the base-change square for the punctured end traits.

## Coefficientwise maps

- `laurentSeriesMap k k₁ : k((t)) → k₁((t))` is the ring homomorphism acting on coefficients
  (`HahnSeries.map`, multiplicative by `HahnSeries.map_mul`).
- `ratFuncMapOfFractionRing k k₁ : k(t) → k₁(t)` acts on coefficients of numerators and denominators. It is
  defined by `IsFractionRing.lift` from `Polynomial.map`, with `ratFuncMapOfFractionRing_algebraMap` on
  polynomials.
- `laurentSeriesMap_comp_ratFuncMapOfFractionRing`: the two maps commute with the inclusions
  `k(t) ⊆ k((t))`. Both composites agree on `k[X]` (on constants and on `X`), and `k(t)` is its
  fraction field.
- `laurentSeriesMap_mem_endField`: the coefficientwise map carries `endField k`, the separable
  closure of `k(t)` in `k((t))`, into `endField k₁`. Take the minimal polynomial over `k(t)` of
  an element of `endField k`; it is separable. Its image under `ratFuncMapOfFractionRing` is separable and has
  the image element as a root.
- `endFieldMap k k₁ : endField k → endField k₁` is the resulting map, coefficientwise by
  `coe_endFieldMap`.

## Existence of base-change data

`exists_isEndGaloisBaseChange` gives base-change data: `endFieldMap k k₁`, its extension
`Langlands.FieldTheory.sepClosureMap` to the separable generic closures, and the restriction
`Langlands.FieldTheory.sepClosureRes` along it (module `Langlands.Galois.SepClosureExtension`).
These satisfy `IsEndGaloisBaseChange k k₁`, including continuity of the restriction.

## The base-change square

Let `j : endField k → endField k₁` act coefficientwise on Laurent series.

- `coe_endConstant` and `coe_endUniformizer_laurentSeries`: the constants and the uniformizer of the end field
  are, as Laurent series, the constant series and `t`.
- `endConstant_comp_of_coe` and `endLineCoordinate_of_coe`: `j` is compatible with the constants
  and carries the coordinate `t ^ ε` of the line to `t ^ ε`.
- `puncturedEndToLine_appTop_coord`: the coordinate of `𝔸¹_k` pulls back to `t ^ ε` on the
  punctured end trait.
- `puncturedEndToGm_comp_gmBaseChange_of_coefficients`: the two maps from the punctured end trait over `k₁` to
  `𝔾_{m,k}` agree, through `𝔾_{m,k₁}` and `gmBaseChange k k₁`, or through `Spec j` and the
  punctured end trait over `k`. After composing with the open immersion `𝔾_{m,k} → 𝔸¹_k`, both
  are maps to the affine line with the same structure map and the same coordinate (Mathlib's
  `AffineSpace.hom_ext`).

All declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.
