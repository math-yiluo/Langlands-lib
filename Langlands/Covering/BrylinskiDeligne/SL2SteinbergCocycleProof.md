# Proof of the two-cocycle identity for Matsumoto's factor on SL₂

The module `Langlands.Covering.BrylinskiDeligne.SL2SteinbergCocycleProof`
proves the theorem `Langlands.Covering.BrylinskiDeligne.sl2SteinbergCocycle`,
whose type is exactly
`Langlands.Covering.BrylinskiDeligne.SL2SteinbergCocycleStatement.{u, v}`:
for every field `F : Type u`, every commutative group `A : Type v`, every
Steinberg cocycle `c : SteinbergCocycle F A` and all `g h k : SL(2, F)`,

```
c.sl2Factor g h * c.sl2Factor (g * h) k =
  c.sl2Factor g (h * k) * c.sl2Factor h k.
```

This is Matsumoto's Corollary 5.12(a). The proof makes no assumption on the
characteristic or the cardinality of `F`. Matsumoto assumes an infinite field
and deduces the corollary from his Theorem 5.10. The proof here does not follow
that route. It is a direct computation from the relations (S1)–(S3) of a
Steinberg cocycle and the identities of his Proposition 5.7, proved in the
module `Langlands.Covering.BrylinskiDeligne.SteinbergCocycleLawsProof`.

The module also defines `SteinbergCocycle.sl2CentralTwoCocycle`, the factor
as a normalized two-cocycle on `SL(2, F)` with trivial action on `A`.

## Notation

Write `c(x, y)` for the value of `c` at units `x, y` of `F`. The relations are
the cocycle identity (S1) `c(x, y) c(xy, w) = c(x, yw) c(y, w)`, the
normalization and inversion law (S2), and the Steinberg relation (S3)
`c(x, y) = c(x, (1 − x) y)` for `x ≠ 1`. Write `s(x, y) = c(x, y²)` for the
square symbol `SteinbergCocycle.squareSymbol` of Proposition 5.7(b). It is
multiplicative in each argument. Write `χ = sl2BruhatUnit`: `χ(g)` is the
lower-left entry of `g` when that entry is nonzero, and the lower-right entry
otherwise. Then `z = c.sl2Factor` is given by
`z(g, h) = c(χ(g), χ(h))⁻¹ c(χ(gh), −χ(g)⁻¹χ(h))` (`SteinbergCocycle.sl2Factor_apply`).

The private lemmas below are identities between values of `c`. Most of their
proofs pass to the additive group `Additive A` and close the resulting
equation with `abel` or `linear_combination`.

## Laws of the square symbol

The quotient formula `c(x, y²) = c(x, y)/c(y, x)`
(`SteinbergCocycle.square_right_eq_div`, Proposition 5.7(c)) gives
`s(x, y) = s(y, x)⁻¹` and `s(x, x) = 1`. Multiplicativity gives the values of
`s` at inverses and quotients in either argument. The two square shifts are:

- `c(x, y u²) = c(x, y) s(x, u)`. This is the cocycle identity at
  `(x, y, u²)`, together with `s(xy, u) = s(x, u) s(y, u)`.
- `c(x u², y) = c(x, y) s(u, y)`. This is the cocycle identity at
  `(u², x, y)`, rewritten by `c(u², w) = c(u, w²)`
  (`SteinbergCocycle.square_left_eq_square_right`, Proposition 5.7(a)) and
  by `s(u, xy) = s(u, x) s(u, y)`.

## The defect on six units

For units `x, y, w` let `f(x, y, w) = c(x, y)⁻¹ c(w, −x⁻¹y)`, so that
`z(g, h) = f(χ(g), χ(h), χ(gh))`. Put

```
a = χ(g),  b = χ(h),  d = χ(k),  p = χ(gh),  q = χ(hk),  r = χ(ghk).
```

The identity to prove is `f(a, b, p) f(p, d, r) = f(a, q, r) f(b, d, q)`.
For arbitrary units `a, b, d, p, q, r` the lemma `factorOnUnits_defect`
computes the defect

```
f(a, b, p) f(p, d, r) / (f(a, q, r) f(b, d, q)) = c(S, R t) / c(S, t),
R = ad/(pq),  S = br/(pq),  t = aq/r.
```

The computation has five steps.

1. Let `Q(x, y, w) = c(w, xy/w) / c(x, y)`. Since
   `−x⁻¹y = −w · (xy/w) · (x⁻¹)²`, the signed multiplier law
   `c(w, v) = c(w, −wv)` (`SteinbergCocycle.neg_mul_right`, Proposition
   5.7(a)) and the square shift give `f(x, y, w) = Q(x, y, w) / s(w, x)`.
2. Put `t₁ = ab/p`, `t₂ = pd/r`, `t₃ = bd/q` and `t₄ = aq/r`. These satisfy
   `p t₁ = ab`, `q t₃ = bd`, `r t₂ = pd`, `r t₄ = aq` and `t₂ t₁ = t₄ t₃`.
   The cocycle identity at the six triples `(a, b, d)`, `(a, q, t₃)`,
   `(p, t₁, d)`, `(p, d, t₁)`, `(r, t₂, t₁)` and `(r, t₄, t₃)`, combined with
   signs `−, +, +, −, +, −`, and the quotient formula for `s(t₁, d)` give
   `Q(a, b, p) Q(p, d, r) / (Q(a, q, r) Q(b, d, q)) = c(t₂, t₁)/c(t₄, t₃) · s(t₁, d)`.
3. Put `u = p/a` and `T = pd/(aq)`. Then `T = R u²`, `t₁ = S t₄`,
   `t₂ = t₄ T` and `t₃ = T t₁`. The cocycle identity at `(t₄, T, t₁)` gives
   `c(t₂, t₁)/c(t₄, t₃) = c(T, t₁)/c(t₄, T)`. The two square shifts and the
   quotient formula `c(R, t₄)/c(t₄, R) = s(R, t₄)` turn this into
   `c(R, t₁)/c(R, t₄) · s(R, t₄) s(u, t₁) s(u, t₄)`.
4. The square-symbol factors from steps 1–3 are
   `s(R, t₄) s(u, t₁) s(u, t₄) s(t₁, d) · s(q, b) s(r, a) / (s(p, a) s(r, p))`.
   After expansion into symbols of `a, b, d, p, q, r`, this product equals
   `s(R, S)⁻¹` by bilinearity, `s(x, y) = s(y, x)⁻¹` and `s(x, x) = 1`
   (`defect_square_terms`).
5. The cocycle identities at `(R, S, t)` and `(S, R, t)` and the quotient
   formula give `c(R, S t)/c(R, t) · s(R, S)⁻¹ = c(S, R t)/c(S, t)`
   (`cocycle_ratio`). With `t = t₄` and `S t₄ = t₁`, steps 1–4 show that the
   defect equals the left side.

## The relation between R and S

The lemma `bruhatRatios` proves that for the six values of `χ` attached to
`g, h, k`, one of `R = 1`, `S = 1`, `R = −S` or `R + S = 1` (in `F`) holds.
It rests on three rules for `χ`. A matrix is upper triangular when its
lower-left entry is `0`.

- If `x` is upper triangular, then `χ(xy) = χ(x)χ(y)` for every `y`
  (`bruhatUnit_mul_of_left_triangular`): the bottom row of `xy` is the
  bottom row of `y` multiplied by the lower-right entry of `x`.
- If `x` is not upper triangular and `y` is, then `χ(xy) = χ(x)/χ(y)`
  (`bruhatUnit_mul_of_right_triangular`): the lower-left entry of `xy` is
  `x₁₀ y₀₀`, and `y₀₀ = y₁₁⁻¹` because `det y = 1`.
- If `x` is not upper triangular and `xy` is, then `χ(y) = −χ(x)/χ(xy)`
  (`bruhatUnit_of_mul_triangular`). This follows from the second rule applied
  to `x⁻¹` and `xy`, since the lower-left entry of `x⁻¹` is `−x₁₀`.

The cases are taken in the following order. Each case assumes that the
matrices of the earlier cases are not upper triangular.

| upper triangular | consequences | relation |
| --- | --- | --- |
| `g` | `p = ab`, `r = aq` | `S = 1` |
| `h` | `p = a/b`, `q = bd` | `R = 1` |
| `gh` | `b = −a/p`, `r = pd` | `R = −S` |
| `k` | `q = b/d`, `r = p/d` | `S = 1` |
| `hk` | `d = −b/q`, `r = a/q` | `R = −S` |
| `ghk` | `q = −a/r`, `d = −p/r` | `R = 1` |

If none of the six matrices is upper triangular, each value of `χ` is a
lower-left entry. Expanding the entries of the products and using
`h₀₀h₁₁ − h₀₁h₁₀ = 1` gives
`g₁₀k₁₀ + h₁₀(ghk)₁₀ = (gh)₁₀(hk)₁₀`, that is `ad + br = pq`, so `R + S = 1`.

## Conclusion

`SteinbergCocycle.sl2Factor_cocycle` shows `c(S, R t) = c(S, t)` in each
case, so the defect is `1`:

- if `R = 1`, the two sides are equal;
- if `S = 1`, both sides are `1` by `SteinbergCocycle.one_left`;
- if `R = −S`, this is the signed multiplier law
  `c(S, t) = c(S, −S t)`;
- if `R + S = 1`, then `S ≠ 1` because `R ≠ 0`, so `R = 1 − S`, and this is
  the Steinberg relation (S3) for `S`.

Unfolding `sl2Factor` and reassociating `g * h * k` then gives the identity.
`sl2SteinbergCocycle` applies `sl2Factor_cocycle` to the data of the
statement.

`SteinbergCocycle.sl2CentralTwoCocycle` is the element of
`Langlands.CentralTwoCocycle (SL(2, F)) A` with value `z(g, h)` at `(g, h)`
(`SteinbergCocycle.sl2CentralTwoCocycle_apply`). Its cocycle condition
`σ(gh, k) σ(g, h) = σ(h, k) σ(g, hk)` is `sl2Factor_cocycle` with the factors
commuted. Its normalization is `SteinbergCocycle.sl2Factor_one_one`.

## Source

H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples
déployés*, Ann. Sci. École Norm. Sup. (4) 2 (1969), 1–62; source
`matsumoto-1969-sous-groupes-arithmetiques`, SHA-256
`4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`.

- Corollary 5.12(a), printed p. 31 (PDF p. 32): the definition of `χ` and the
  cocycle `z_c(g, g') = c(χ(g), χ(g'))⁻¹ c(χ(gg'), −χ(g)⁻¹χ(g'))`. Matsumoto
  deduces it from Theorem 5.10, printed p. 30, for an infinite field.
- Proposition 5.7(a)–(c), printed pp. 28–29 (PDF pp. 29–30): the signed
  multiplier law, `c(x², y) = c(x, y²)`, the bilinearity of `s` and the
  quotient formula, used here through
  `Langlands.Covering.BrylinskiDeligne.SteinbergCocycleLawsProof`.
