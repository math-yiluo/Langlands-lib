# The vanishing residue of MW §I.6.2, Lemma (i), from its steps

Module `Langlands.Representation.NormalizedIntertwining.SpehDiscretePairResidueReduction`.

`spehDiscretePairResidue_of_inputs` proves `SpehDiscretePairResidueStatement` (module
`SpehDiscretePairInputs`; Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS
(4) 22 (1989), §I.6.2, proof of (i), printed pp. 619–621) from the three statements of the
module `SpehDiscretePairResidueInputs`, at the same universe levels:

- `SpehDiscretePairOffPoleHolomorphyStatement` (holomorphy when the pole condition
  `1 ≤ k ≤ min(Δ.length, Δ'.length)` fails),
- `SpehDiscretePairResidueImageStatement` (under the pole condition, the residue composed with
  an injection factors through `d × d' × J(δ, −a, 0)`, `k = a + 1`),
- `SpehDiscretePairResidueHomVanishingStatement` (every intertwining map from `I(J, s)` to
  that representation is zero).

This is MW's own argument: "Si ces conditions ne sont pas vérifiées, (2), (3) et (4)
impliquent l'holomorphie" (p. 620) for the first case, and "Il résulte de (5), que N = 0"
(p. 620) for the second.

## Proof

Fix the data, `s` with `IsSpehDiscretePairPoint … k s`, a normalized presentation `P₀` and a
family `Q` regular at `s` with
`P₀.den · Q.num = Q.den · (1 − q^{−((s'_0 − s'_1) − (s_0 − s_1))}) · P₀.num`.

- If `¬(1 ≤ k ∧ k ≤ min(Δ.length, Δ'.length))`, the first statement gives
  `IsNormalizedHolomorphicAt … σ J s`, and
  `polarResidue_eq_zero_of_isNormalizedHolomorphicAt` (module `PolarResidueVanishing`, with
  `(i, j) = (0, 1)`) gives `Q.value s = 0`.
- Otherwise put `a = k − 1`, so `k = a + 1 ≤ min(Δ.length, Δ'.length)`. The second statement
  gives `B`, `K`, `u` with `IsSpehDiscretePairResidueImage … a s B K u`, a representation `X`
  and intertwining maps `ι` (injective), `j`, `g` with `ι ∘ Q.value s = j ∘ g`. The third
  statement, applied to the same `B`, `K`, `u`, gives `g = 0`. Then
  `Representation.IntertwiningMap.eq_zero_of_comp_eq_comp_zero` gives `Q.value s = 0`.

`Representation.IntertwiningMap.eq_zero_of_comp_eq_comp_zero` is the elementary lemma: if
`ι ∘ f = j ∘ g` for intertwining maps with `ι` injective and `g = 0`, then `f = 0`; it is
proved by evaluating at each vector.

The existential conclusions are taken apart with `Exists.elim`.
