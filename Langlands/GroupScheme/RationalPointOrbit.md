# The orbit domain and rational stabilizer

## Setting

Let `k` be a field, `S = Spec k`, and `G` a group scheme over `S` with
smooth structure morphism and connected underlying space. Let `X` be an
integral separated scheme over `S` and `B : GroupTranslationChart G X` a
common nonempty open chart of `G` and `X`. The module
`Langlands.GroupScheme.GroupTranslationChart` defines the maximal
translation `G ×ₖ X ⇢ X` extending left multiplication on the chart,
with domain `B.domainOver B`, open immersion `B.domainInclusion B` into
`G.X ⊗ X` and morphism `B.actionHom B` to `X`. Fix a `k`-point `x` of
`X`, that is, a morphism `x : Spec k ⟶ X` over `S`.

## The orbit map

`pointOrbitPair G x : G.X ⟶ G.X ⊗ X` is the morphism `g ↦ (g, x)`.
`B.pointOrbitDomain x` is the pullback of `B.domainInclusion B` along
it, with projections `B.pointOrbitInclusion x` to `G.X` and
`B.pointOrbitLift x` to `B.domainOver B`. The first projection is an
open immersion, so the orbit domain is the open subscheme of `G` of the
points `g` at which translation of `x` is defined. It is locally of
finite type over `k`. `B.pointOrbitMap x` is the composite of
`B.pointOrbitLift x` with `B.actionHom B`, the morphism `g ↦ g · x` from
the orbit domain to `X`.

## The rational stabilizer

For a `k`-point `g` of `G`, `B.FixesAt x g` says that there is a
`k`-point `w` of `B.domainOver B` with
`w ≫ B.domainInclusion B = lift g x` and `w ≫ B.actionHom B = x`:
translation by `g` is defined at `x` and fixes it.
`fixesAt_iff_pointOrbit` shows that this holds exactly when `g` is the
image of a `k`-point of the orbit domain that the orbit map sends to
`x`.

If `B.FixesAt x 1` holds, `B.pointStabilizerMonoid x` is the submonoid
of `G(k)` of the `g` with `B.FixesAt x g`. Closure under products is the
constant-parameter composition law `action_mul_const` of
`Langlands.GroupScheme.RationalTranslationConstantComposition`, applied
with test scheme `Spec k`.

## `stabilizerClosure_preimage`

Assume in addition that `k` is algebraically closed, that `X` is locally
of finite type over `k`, and that `B.FixesAt x 1` holds. Let `Σ` be the
set of points of the underlying space of `G` that are images of the
`k`-points in `B.pointStabilizerMonoid x`
(`rationalPointImage G`), and let `closure Σ` be its topological
closure in `G`. Then `stabilizerClosure_preimage` is an equality of
subsets of the underlying space of the orbit domain:

```text
(B.pointOrbitInclusion x)⁻¹(closure Σ) = (B.pointOrbitMap x)⁻¹({x}).
```

The right side is the underlying set of the fiber of the orbit map over
the closed point `x`. Its points need not be rational: a nonclosed point
of the fiber is in the closure of the rational stabilizer points without
being one of them. The rational stabilizer itself consists only of
closed points.

For the proof, the point `x` is closed in `X`, so the fiber `C` is
closed in the orbit domain. Every point of `Σ` in the orbit domain lies
in `C` by `fixesAt_iff_pointOrbit`. The inclusion of the orbit domain is
an open map, so the preimage of the closure is the closure of the
preimage, which lies in `C`. Conversely, the orbit domain is locally of
finite type over the field and hence a Jacobson space, so the closed
points of `C` are dense in `C`. Since `k` is algebraically closed, a
closed point of the orbit domain is the image of a `k`-point. If it lies
in `C` the orbit map sends that `k`-point to `x`, so its image in `G`
lies in `Σ`. Hence `C` is contained in the preimage of `closure Σ`.

## Source

J. S. Milne, *A Proof of the Barsotti–Chevalley Theorem on Algebraic
Groups*, [arXiv:1311.6060v2](https://arxiv.org/abs/1311.6060v2), §4,
proof of Proposition 4.1, p. 8. There `k` is algebraically closed, and
for a point `P` at which the unit acts the isotropy group is the
closure of the set of `g` with `g P` defined and equal to `P`. The
definitions and the closure identity here are derived from that
construction for the chart-induced translation of this module. The
comparison with the fiber of the orbit map is not stated in the source.
