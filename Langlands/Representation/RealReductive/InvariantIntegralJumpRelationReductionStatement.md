# Reduction of Harish-Chandra's jump relation to the jump identity

Module `Langlands.Representation.RealReductive.InvariantIntegralJumpRelationReductionStatement`,
namespace `Langlands.RealReductive`. The module states one proposition,
`InvariantIntegralJumpRelationReductionStatement`, and proves nothing.

## Statement

`InvariantIntegralJumpRelationReductionStatement` is the implication

```
InvariantIntegralRegularityStatement.{u, v} →
  InvariantIntegralJumpIdentityStatement.{u, v} →
    InvariantIntegralJumpRelationStatement.{u, v}
```

with `u` the universe of the algebra `𝔸` and `v` that of the group `G` in all three
propositions. They are stated in the modules
`Langlands.Representation.RealReductive.InvariantIntegralRegularityStatement`,
`Langlands.Representation.RealReductive.InvariantIntegralJumpIdentityStatement` and
`Langlands.Representation.RealReductive.InvariantIntegralJumpRelationStatement`.

## What the implication separates

`InvariantIntegralJumpRelationStatement` (Harish-Chandra's jump relation; Bouaziz 1994, §3.2,
condition I3, printed p. 580) asserts, for a θ-stable Cartan subalgebra `𝔥` and a noncompact
imaginary root `α`:

1. a normalized root plane `(T, U, V)` of `α` exists;
2. the Cayley transform `𝔥' = ker α ⊕ ℝ V` of `𝔥` is a θ-stable Cartan subalgebra whose split
   rank is that of `𝔥` plus one, with the vector `V' = V` and the map `κ(Y) = Y − Im α(Y) T`
   into `𝔥' ∩ ⁰𝔤`;
3. a semiregular point `x = (s, z)` of the wall of `α` has `s ∈ H'`, and every point `x'` over
   `s` of the ρ-cover of a positive system of `𝔥'` lies in `H̃''`;
4. the one-sided limits of `∂(u) F_f^H` along `t ↦ x exp~(tT)` exist; and
5. their difference is `c · ∂(c_α u) E'(x')` for some `c ≠ 0`.

`InvariantIntegralJumpIdentityStatement` is item 5 alone, with the conclusions of items 2 and 3
that it needs (`𝔥'` θ-stable Cartan, `x' ∈ H̃''`) and the existence of the limits taken as
hypotheses. Items 1–3 are statements about the Lie algebra, its root decomposition and the
root characters: in Bouaziz's setting (printed p. 579) the root plane and the Cayley transform
come from an `sl(2, ℝ)`-triple of the root `α`, and `s` centralizes this triple because
`ξ_α(s) = 1`. Item 4 follows from clause (a) of `InvariantIntegralRegularityStatement`: the
derivatives `∂(T) ∂(u) E` of a smooth extension `E` of `F_f^H` are bounded on `H̃''`, which
contains the points `x exp~(tT)` for small `t ≠ 0`, so `t ↦ ∂(u) F_f^H(x exp~(tT))` is
Lipschitz on each side of `0` and has one-sided limits.

## Sources

- A. Bouaziz, *Intégrales orbitales sur les groupes de Lie réductifs*, Ann. Sci. École Norm.
  Sup. (4) 27 (1994), 573–609: §3.2, the jump data `(s, H, Ψ, H', Ψ', c_α)` and conditions
  I1–I4, printed pp. 579–580.
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986: §XI.3, (11.34)–(11.36), printed p. 398, and §XI.4,
  item (3), printed pp. 402–403.
