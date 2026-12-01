# Only degree `-1` contributes at `∞`: reduction to two comparisons

`PerverseInfinityDegreeReductionStatement` is the implication

```
ClosedStalkVanishingStatement → InfinityMonodromyRankStatement → PerverseInfinityDegreeStatement
```

at the universe `u` of the finite fields. The theorem `perverseInfinityDegree_of_inputs` proves
it.

## The statements

The conclusion `PerverseInfinityDegreeStatement` (module
`Langlands.Correspondence.Laumon.InfinityMonodromyProperties`) says: for a finite field `k`, a
prime `ℓ` different from its characteristic and a bounded constructible complex `K` on the affine
line `A = fourierLine k` whose Weil realization is perverse (`WeilComplex.IsCurvePerverse`), the
local monodromy `infinityMonodromy k ℓ K n` of `𝓗ⁿK` at `∞` has dimension `0` for every `n ≠ -1`.
This is Laumon 1987, (2.2.1), p. 155: for a perverse complex on a curve only `𝓗⁻¹` contributes
to the local monodromy at a point at infinity.

The premises are:

* `ClosedStalkVanishingStatement` (module `Langlands.Correspondence.Laumon.CurvePerverseLissityInputs`):
  for a bounded constructible complex `K` on a separated scheme of finite type over a finite
  field, an integer `i` and an open `U`, if the geometric stalk of `𝓗ⁱ` of the Weil realization of
  `K` vanishes at every closed point of `U`, then the restriction of `𝓗ⁱK` to `U` is zero.
* `InfinityMonodromyRankStatement` (module `Langlands.Correspondence.Laumon.FourierRankComparisons`):
  for every `K` on `A` and every `n`, `infinityMonodromy k ℓ K n` has the dimension of the generic
  geometric stalk of `𝓗ⁿK` (Laumon (2.1.1), p. 151, and (2.1.2.1), p. 152).

## The proof

The argument is the one Laumon gives in the proof of Lemme (2.2.1.1), p. 155: for perverse `K`,
`𝓗⁰K` has punctual support and `𝓗ⁿK = 0` for `n ∉ {-1, 0}` (Laumon cites [B-B-D] (4.0)), and
the punctured trait at `∞` maps to the generic point of `A`.

1. The affine line is smooth of relative dimension `1` over `k`
   (`AffineSpace.smoothOfRelativeDimension_over`), so the lemmas of
   `Langlands.Correspondence.Laumon.CurvePerverseLocalTerms` apply to `fourierLine k`.
2. `exists_open_isZero_of_isCurvePerverse`, which uses `ClosedStalkVanishingStatement`, gives a
   nonempty open `V` of `A` (the complement of the finite support of `𝓗⁰` of the Weil
   realization) on which `𝓗ⁿK` restricts to zero for every `n ≠ -1`.
3. `isZero_genericStalk_of_isZero_restrict`: the generic geometric point factors through the
   nonempty open `V`, so the generic stalk of `𝓗ⁿK` is zero, and its dimension is `0`.
4. `InfinityMonodromyRankStatement` identifies the dimension of `infinityMonodromy k ℓ K n` with
   that of the generic stalk of `𝓗ⁿK`.

The module does not prove `ClosedStalkVanishingStatement` or `InfinityMonodromyRankStatement`,
so it does not prove `PerverseInfinityDegreeStatement` itself.

## Source

G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), 131–210: (2.1.1), p. 151; (2.1.2.1), p. 152; (2.2.1) and the
proof of Lemme (2.2.1.1), p. 155.
