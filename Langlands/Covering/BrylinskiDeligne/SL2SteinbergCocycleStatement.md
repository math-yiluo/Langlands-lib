# The SL₂ cocycle associated to a Steinberg cocycle

The module `Langlands.Covering.BrylinskiDeligne.SL2SteinbergCocycleStatement`
defines the proposition `SL2SteinbergCocycleStatement`. It states that
Matsumoto's factor on `SL(2, F)` is a two-cocycle. The file states this
identity and does not prove it.

## Statement

Let `F : Type u` be a field, `A : Type v` a commutative group and
`c : SteinbergCocycle F A`, a map `Fˣ × Fˣ → A` satisfying Matsumoto's
relations (S1)–(S3) (module
`Langlands.Covering.BrylinskiDeligne.SymplecticSteinbergK2`). Then for all
`g h k : SL(2, F)`,

```
c.sl2Factor g h * c.sl2Factor (g * h) k =
  c.sl2Factor g (h * k) * c.sl2Factor h k.
```

Here `c.sl2Factor g h = c(χ(g), χ(h))⁻¹ * c(χ(g * h), -(χ(g)⁻¹ * χ(h)))`, with
`χ = sl2BruhatUnit` the lower-left entry of a matrix when it is nonzero and the
lower-right entry otherwise (module
`Langlands.Covering.BrylinskiDeligne.SL2SteinbergFactor`). The identity is the
two-cocycle condition for the trivial action of `SL(2, F)` on `A`; it makes
`A × SL(2, F)`, with the product `(a, g)(b, h) = (a b z(g, h), g h)` twisted by
the factor `z = c.sl2Factor`, a group. The factor has value one at the identity
pair by `SteinbergCocycle.sl2Factor_one_one`, in the same module.

The two universe levels are independent. There is no hypothesis on the size or
the characteristic of the field.

## Source

H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples
déployés*, Ann. Sci. ENS (4) 2 (1969), Corollary 5.12(a), printed p. 31
(PDF p. 32), with Theorem 5.10, printed p. 30, and Proposition 5.7, printed
pp. 28–29; source `matsumoto-1969-sous-groupes-arithmetiques`, SHA-256
`4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`.
Corollary 5.12(a) says that for a Steinberg cocycle `c` the function
`z_c(g, g') = c(χ(g), χ(g'))⁻¹ c(χ(gg'), −χ(g)⁻¹χ(g'))` is a cocycle on
`SL₂(k)` with values in `A`.

## The hypothesis that the field is infinite

From printed p. 23 on, Matsumoto assumes, unless stated otherwise, that the
field `k` is infinite, and he recalls this hypothesis just before Theorem 5.10,
from which he deduces Corollary 5.12. The statement here is for every field,
because the identity does not need the hypothesis:

- Over a finite field the identity is trivial. Matsumoto records on printed
  p. 28, citing Steinberg, that when `k` is finite every map `kˣ × kˣ → A`
  satisfying (S1)–(S3) is trivial. Then `c` takes only the value `1`, and so
  does the factor.
- Over every field the identity can be derived from (S1)–(S3) without the
  extensions of Theorem 5.10. It is an equation between values of `c` at the
  six units `χ(g), χ(h), χ(k), χ(gh), χ(hk), χ(ghk)`. The identities of
  Proposition 5.7(a)–(b), such as `c(x, y) = c(x, −xy)` and the bilinearity of
  `(x, y) ↦ c(x, y²)`, are derived there from (S1)–(S3) alone and hold over
  every field. The derivation goes by cases on which of the six matrices `g`,
  `h`, `k`, `gh`, `hk`, `ghk` are upper triangular. If `g` is upper triangular,
  then `χ(gx) = χ(g)χ(x)` for every `x`, and the identity follows from (S1) and
  Proposition 5.7(a)–(b). If none of the six matrices is upper triangular, then
  `χ` is the lower-left entry of each of them. The Cauchy–Binet formula then
  gives `χ(g)χ(k) + χ(h)χ(ghk) = χ(gh)χ(hk)`, which is where (S3) enters.

The statement does not contain part (b) of the corollary: the map sending `c`
to the class of `z_c` is an isomorphism from the group of Steinberg cocycles on
`kˣ` with values in `A` onto `H²(SL₂(k), A)`.
