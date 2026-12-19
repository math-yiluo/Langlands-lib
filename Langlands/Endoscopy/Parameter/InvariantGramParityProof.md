# Parity of invariant Gram matrices: proof

`Langlands.Endoscopy.Parameter.invariantGramParity` proves
`Langlands.Endoscopy.Parameter.InvariantGramParityStatement`.

The argument is Schur's lemma applied to a second invariant pairing, as in Arthur
(2013, §1.2, p. 7, the relation `ᵗA_i = c_i A_i`) and Mok (§2.2, (2.2.3)–(2.2.6)).

## Matrix and pairing

Three private lemmas translate between an invertible matrix `A` and the bilinear
form `B = A.toBilin'`: equality of matrices is equality of forms; the invariance
equation `(ρ (c g))ᵀ A (ρ g) = A` is invariance
`B (ρ (c g) x) (ρ g y) = B x y`; and the parity equation `Aᵀ = ε • (A * R)` is
`B x y = ε · B y (R x)`. Since `det A ≠ 0`, `B` is nondegenerate, so `B` is an
invariant pairing (`IsInvariantPairing D ρ B`).

## The flipped pairing

Put `C x y = B y (ρ(d) x)`. By `D.twice`, `c (c g) = d⁻¹ g d`, so
`ρ(g) = ρ(d) ρ(c (c g)) ρ(d)⁻¹`. Invariance of `B` under `g = d` (with `c d = d`,
`D.fixed`) says `B (ρ(d) x) (ρ(d) y) = B x y`. Using these and invariance of `B` under
`c g`, one computes

```
C (ρ (c g) x) (ρ g y) = B (ρ g y) (ρ(d) ρ (c g) x)
                      = B (ρ(d) ρ (c (c g)) ρ(d)⁻¹ y) (ρ(d) ρ (c g) x)
                      = B (ρ (c (c g)) ρ(d)⁻¹ y) (ρ (c g) x)
                      = B (ρ(d)⁻¹ y) x
                      = B y (ρ(d) x) = C x y,
```

where the fourth equality is invariance at `c g` and the fifth is invariance under `ρ(d)`
again. So `C` is again invariant. By Schur's lemma for the irreducible representation
(`IsInvariantPairing.proportional`), `C = a • B` for some `a ∈ ℂ`, that is,
`B y (ρ(d) x) = a · B x y`.

## The sign

Applying this relation twice and using invariance of `B` under `ρ(d)` gives
`B x y = a² · B x y`. The space is nontrivial (an irreducible module is nonzero), and
nondegeneracy gives `x, y` with `B x y ≠ 0`, so `a² = 1` and `a = ±1`. The same
relation reads `B x y = a · B y (ρ(d) x)`, so `a` is a parity of `ρ`
(`HasParity D ρ a`) and `A` satisfies the parity equation with `ε = a`. Uniqueness of
the parity of an irreducible representation is `HasParity.unique`.

The Lean proof depends only on the standard axioms.
