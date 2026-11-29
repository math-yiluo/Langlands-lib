# Matsumoto's factor formula on SL₂

The module `Langlands.Covering.BrylinskiDeligne.SL2SteinbergFactor` defines the
function of two elements of `SL(2, F)` that Matsumoto's Corollary 5.12(a) builds
from a Steinberg cocycle on `Fˣ`, for an arbitrary field `F`.

## The unit χ(g)

Matsumoto writes an element of `SL₂(k)` as the matrix with rows `(s, t)` and
`(u, v)` and sets `χ(g) = v` or `u` according as `u = 0` or not. In Mathlib's
`SL(2, F)` the entries are indexed from `0`, so `u = g 1 0` (lower left) and
`v = g 1 1` (lower right).

- `sl2BruhatUnit g : Fˣ` is `g 1 0` when `g 1 0 ≠ 0` (the large Bruhat cell)
  and `g 1 1` when `g 1 0 = 0` (the upper triangular cell). The definition
  decides `g 1 0 = 0` classically, so no decidable equality on `F` is assumed.
- `sl2_lowerRight_ne_zero` proves that `g 1 1 ≠ 0` when `g 1 0 = 0`: by
  `Matrix.det_fin_two` the determinant equation `g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1`
  becomes `g 0 0 * g 1 1 = 1`. This makes the second case a unit.
- The evaluation formulas are `sl2BruhatUnit_of_eq_zero` and
  `sl2BruhatUnit_of_ne_zero` (equalities of units with `Units.mk0` of the entry)
  and their field-valued forms `coe_sl2BruhatUnit_of_eq_zero`
  (`(sl2BruhatUnit g : F) = g 1 1` when `g 1 0 = 0`) and
  `coe_sl2BruhatUnit_of_ne_zero` (`(sl2BruhatUnit g : F) = g 1 0` when
  `g 1 0 ≠ 0`). Each is proved by unfolding the definition and reducing the
  `if` with the hypothesis.
- `sl2BruhatUnit_one` proves `sl2BruhatUnit 1 = 1`: the identity matrix has
  lower-left entry `0` and lower-right entry `1`.

## The factor formula

For a commutative group `A` and `c : SteinbergCocycle F A` (Matsumoto's
relations (S1)–(S3), from the module
`Langlands.Covering.BrylinskiDeligne.SymplecticSteinbergK2`), writing `χ` for
`sl2BruhatUnit`,

```
c.sl2Factor g h = c(χ(g), χ(h))⁻¹ * c(χ(g * h), -(χ(g)⁻¹ * χ(h))).
```

This is Matsumoto's `z_c(g, g') = c(χ(g), χ(g'))⁻¹ c(χ(gg'), −χ(g)⁻¹χ(g'))`, with
`g' = h`; the negation and the product are taken in `Fˣ`. The theorem
`SteinbergCocycle.sl2Factor_apply` restates the definition.

`SteinbergCocycle.sl2Factor_one_one` proves `c.sl2Factor 1 1 = 1`. Since
`1 * 1 = 1` and `sl2BruhatUnit 1 = 1`, both values of `c` in the formula have
first argument `1`, and `SteinbergCocycle.one_left` (`c 1 a = 1`) makes each of
them `1`.

## Scope

Every declaration of the module holds over an arbitrary field, with no
assumption on its size or characteristic. The module does not prove the
cocycle identity of Corollary 5.12(a), that `sl2Factor` is a two-cocycle on
`SL(2, F)`, nor the isomorphism of Corollary 5.12(b). Matsumoto derives
Corollary 5.12 from Theorem 5.10, which is stated in §5 for infinite fields.

## Source

H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples
déployés*, Ann. Sci. École Norm. Sup. (4) 2 (1969), 1–62, Corollary 5.12 and
the formula for `z_E` preceding it, printed p. 31 (PDF p. 32). Source ID
`matsumoto-1969-sous-groupes-arithmetiques`, SHA-256
`4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`.
