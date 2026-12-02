# Continuity of the tame symbol

The theorem `Langlands.KTheory.tameSymbol_continuous` proves
`Langlands.KTheory.TameSymbolContinuousStatement v` for every field `F` in
any universe and every valuation `v : Valuation F ℤᵐ⁰`. The field `F` carries
the topology of `Valued.mk' v`, the units `Fˣ` carry the unit topology,
`Fˣ × Fˣ` carries the product topology, and the units of the residue field of
`v.valuationSubring` carry the discrete topology. The proof uses `tameSymbol v`
from `Langlands.KTheory.TameSymbol` and `tameSteinbergSymbol v` from
`Langlands.KTheory.TameResidue`.

## Proof

The proof shows that the map `(a, b) ↦ tameSymbol v a b` is constant on a
neighbourhood of every pair `p = (a₀, b₀)`.

1. The set `{x : F | v x < 1}` is a neighbourhood of `0` by
   `Valued.mem_nhds_zero` with radius `1` in the value group. This radius is
   available for every valuation, including the trivial valuation.
2. For a continuous map `g` from `Fˣ × Fˣ` to `Fˣ`, coercion to `F`, multiplication
   by `(g p)⁻¹` and subtraction of `1` give a continuous function taking
   value `0` at `p`. Thus `v (g q / g p − 1) < 1` for `q` near `p`, which
   makes `g q / g p` a principal unit. The proof applies this to the two projections.
3. The private lemma `tameSymbol_eq_of_principalRatio_left` shows
   `tameSymbol v a b = tameSymbol v a' b` when `a / a'` is a principal unit.
   It writes `a = (a / a') · a'`, uses multiplicativity of the Steinberg
   symbol in the first variable (`map_mul_left`) and the triviality of the
   symbol on a principal unit in the first slot
   (`tameSymbol_principalUnit_left`).
4. For `q = (a, b)` near `p`, the lemma gives
   `tameSymbol v a b = tameSymbol v a₀ b`. In the second slot, the lemma
   applied to `b / b₀` and the exchange law `tameSymbol_swap` (exchanging
   the arguments inverts the value) give
   `tameSymbol v a₀ b = tameSymbol v a₀ b₀`.

The symbol agrees near `p` with the constant map of value `tameSymbol v a₀ b₀`.
The proof uses `tendsto_const_nhds.congr'` to conclude continuity at `p`.

## Source

The proposition extends the continuity assertion of John Milnor, *Introduction to
Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), Lemma 11.5,
printed p. 98 (PDF p. 102), to all valuations into `ℤᵐ⁰`. Milnor states
continuity for discrete valuations whose additive order maps \(F^\times\)
onto \(\mathbb Z\). The argument above uses the symbol laws and the
neighbourhood of radius `1`, which also apply when the value group is a
proper subgroup.

Literature ID `milnor-1971-introduction-algebraic-k-theory`, SHA-256
`cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`.
