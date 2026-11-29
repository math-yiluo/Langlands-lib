# The power map `t ↦ t ^ N` of the end field

The module `Langlands.Correspondence.Laumon.EndPowerMap` constructs, for `N ≥ 1`, the ring
endomorphism of the end field `endField k` (the separable closure of `k(t)` in `k((t))`, from
`Langlands.Correspondence.Laumon.Traits`) obtained by substituting `t ^ N` for `t`. On the
punctured end trait it is the map lying over the power map `x ↦ x ^ N` of the line.

## Declarations

- `laurentPowerMap k N hN : LaurentSeries k →+* LaurentSeries k`: the substitution
  `∑ aₙ tⁿ ↦ ∑ aₙ t^(N n)`, Mathlib's `HahnSeries.embDomainRingHom` along the strictly monotone
  additive map `n ↦ N n` of `ℤ`. `laurentPowerMap_single` (`single n r ↦ single (N n) r`) and
  `laurentPowerMap_C` (constants are fixed) describe it.
- `ratFuncPowerMap k N hN : RatFunc k →+* RatFunc k`: the substitution `X ↦ X ^ N`, the extension
  to the fraction field (`IsFractionRing.lift`) of `Polynomial.expand k N`.
  `ratFuncPowerMap_algebraMap` (on polynomials it is `expand`), `ratFuncPowerMap_X`
  (`X ↦ X ^ N`) and `ratFuncPowerMap_algebraMap_const` (constants are fixed).
- `laurentPowerMap_algebraMap`: the expansion map `k(t) → k((t))` intertwines the two
  substitutions. Both sides are ring maps out of the fraction field of `k[X]`, so it suffices to
  compare them on `k[X]` (`IsLocalization.ringHom_ext`), and there on constants and on `X`, which
  goes to `single N 1 = (single 1 1) ^ N` on both sides.
- `laurentPowerMap_mem_endField`: the substitution maps `endField k` into itself. If `a` is
  separable over `k(t)` with minimal polynomial `P`, the polynomial obtained by applying
  `ratFuncPowerMap` to the coefficients of `P` is separable (`Polynomial.Separable.map`) and
  vanishes at the image of `a` (by the previous item and `Polynomial.hom_eval₂`); the minimal
  polynomial of the image divides it, hence is separable.
- `endPowerMap k N hN : endField k →+* endField k`: the restriction of `laurentPowerMap`
  (`coe_endPowerMap`). `endPowerMap_algebraMap` (on rational functions it is
  `ratFuncPowerMap`), `endPowerMap_constant` (constants are fixed), `endPowerMap_endUniformizer`
  (`t ↦ t ^ N`, at every end `e`) and `endPowerMap_endLineCoordinate` (the coordinate `t ^ ε` of
  the punctured end goes to `(t ^ ε) ^ N`).

## Provenance

These are elementary constructions on Laurent series and rational functions; no published
statement is followed.
