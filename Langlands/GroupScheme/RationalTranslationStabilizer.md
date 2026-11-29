# The connected closed stabilizer of rational translation

## Setting

Let `k` be an algebraically closed field and `S = Spec k`. Let `G` be a
group scheme over `S` with smooth structure morphism and connected
underlying space. Its structure morphism is then quasi-compact
(`quasiCompact_of_smooth_connected`), so this is not a separate
hypothesis. Let `X` be a scheme over `S` that is integral, separated and
locally of finite type, and let `B : GroupTranslationChart G X` be a
common nonempty open chart of `G` and `X`.

As in `Langlands.GroupScheme.GroupTranslationChart`, the maximal
translation `G ×ₖ X ⇢ X` extending left multiplication on the chart has
domain `B.domainOver B`, with open immersion `B.domainInclusion B` into
`G.X ⊗ X` and morphism `B.actionHom B` to `X`. For a `k`-point `x` of
`X`, the module `Langlands.GroupScheme.RationalPointOrbit` defines the
orbit domain `B.pointOrbitDomain x`, the open subscheme of `G` where
translation of `x` is defined, with open immersion
`B.pointOrbitInclusion x` into `G.X` and orbit map `B.pointOrbitMap x`
to `X`.

## `SmoothFixedStabilizerStatement`

`SmoothFixedStabilizerStatement B` is the following proposition, for
`k`, `G`, `X` and `B` as above. Let `x` be a `k`-point of `X` and `e` a
`k`-point of the orbit domain of `x` such that

- `e ≫ B.pointOrbitInclusion x = 1`, the unit of `G(k)`, and
- `e ≫ B.pointOrbitMap x = x`.

So translation by the unit is defined at `x` and has value `x`. Suppose
that the underlying space of the orbit domain has a point `y`, not
assumed rational, such that `y` is different from the point `e`, `y`
specializes to `e`, and the orbit map sends `y` to the point `x`. That
is, `y` is a strict generalization of the unit inside the underlying set
of the fiber of the orbit map over `x`.

Then there are a group scheme `H` over `S`, a homomorphism `i : H ⟶ G`
and a morphism `b : H.X ⟶ B.domainOver B` over `S` such that

- `i` is a closed immersion (`IsClosedSubgroup i`),
- `H` is smooth over `k` and its underlying space is connected,
- the underlying space of `H` has at least two points,
- `b ≫ B.domainInclusion B = lift i.hom.hom (toUnit H.X ≫ x)`, and
- `b ≫ B.actionHom B = toUnit H.X ≫ x`.

The last two conditions say that the whole morphism `h ↦ (i(h), x)` from
`H` to `G ×ₖ X` factors through the maximal translation domain and that
translation has constant value `x` on it. Local finite type of `X` is a
hypothesis of the proposition; it is an instance argument of
`SmoothFixedStabilizerStatement`.

The theorem `exists_smoothFixedStabilizer` proves
`SmoothFixedStabilizerStatement B`.

## Proof of `exists_smoothFixedStabilizer`

*The subgroup.* The hypotheses on `e` say that `B.FixesAt x 1` holds, so
the rational stabilizer `M = B.pointStabilizerMonoid x` is a submonoid
of `G(k)`. Let `Σ` be the set of points of `G` underlying the elements
of `M`. By `exists_rationalMonoidClosure` of
`Langlands.GroupScheme.RationalMonoidClosure` there is a smooth closed
subgroup `l : L ⟶ G` whose underlying set is the topological closure of
`Σ`. Let `H` be the identity component of `L`
(`SmoothFieldComponent.group`), an open subgroup of `L`, and let `i` be
the composite `H ⟶ L ⟶ G`. It is a closed immersion, and `H` is smooth,
connected, geometrically connected and integral.

*Two points.* By `stabilizerClosure_preimage` the preimage of the
closure of `Σ` in the orbit domain is the underlying set of the fiber of
the orbit map over `x`:

```text
(B.pointOrbitInclusion x)⁻¹(closure Σ) = (B.pointOrbitMap x)⁻¹({x}).
```

This is an equality of sets of scheme points. It does not say that the
points of the fiber are rational stabilizer points. The point `y` lies
on the right side, so its image in `G` lies in the closure of `Σ` and is
the image of a point `q` of `L`. Since `l` is a closed embedding, `q`
specializes to the unit of `L`. The identity component is open in `L`
and contains the unit, so it contains `q`. The points `q` and the unit
of `H` are different because `y` is different from `e`.

*Rational points of an open piece fix `x`.* Let `V` be the open of `H`
of points whose image in `G` lies in the orbit domain. It contains the
unit. Let `g` be a `k`-point of `H` in `V`. Its image in `G` is a
closed point of the closure of `Σ` that lies in the orbit domain, so by
the displayed equality the orbit map sends it to `x`. Hence
`B.FixesAt x (i(g))` holds by `fixesAt_iff_pointOrbit`.

*All rational points fix `x`.* The private lemma `exists_factor_in_open`
shows that every `k`-point `g` of `H` is a product `u * v` of two
`k`-points in `V`. The opens `V` and `g · V⁻¹` are nonempty in the
irreducible space `H`, so they meet in a nonempty open. The scheme `H`
is locally of finite type over `k`, hence a Jacobson space, so this open
contains a closed point. Since `k` is algebraically closed, that closed
point is a `k`-point `u`, and `v = u⁻¹ * g` lies in `V`. Irreducibility
alone would not give a rational point; algebraic closedness is used
here. Since `M` is a submonoid, `i(g) = i(u) * i(v)` lies in `M`.

*The factorization.* The preimage in `H` of the complement of the
maximal translation domain under `h ↦ (i(h), x)` is closed. If it were
nonempty it would contain a closed point, which is a `k`-point `g`. But
`(i(g), x)` lies in the domain because `i(g)` fixes `x`. So the morphism
factors through the domain, giving `b`.

*The value.* The two morphisms `b ≫ B.actionHom B` and
`toUnit H.X ≫ x` from `H` to `X` agree at every closed point of `H`,
since each is a `k`-point `g` with `i(g)` fixing `x`. The scheme `H` is
reduced and locally of finite type over `k`, and `X` is separated, so
the two morphisms are equal (Mathlib's
`AlgebraicGeometry.ext_of_apply_eq`).

## Source

J. S. Milne, *A Proof of the Barsotti–Chevalley Theorem on Algebraic
Groups*, [arXiv:1311.6060v2](https://arxiv.org/abs/1311.6060v2), §4,
proof of Proposition 4.1, p. 8. Over an algebraically closed field,
Milne takes a boundary point `P` at which the unit acts, forms the
closure `H` in `G` of the set of `g` with `g P = P`, and bounds its
dimension below by `dim G − dim D ≥ 1`.

The proposition here is derived from that step and differs from it. The
model is any integral separated scheme locally of finite type with a
group chart, and the point is any `k`-point at which the unit acts. In
place of the dimension bound the hypothesis is a strict generalization
of the unit in the orbit fiber. The conclusion is the identity component
of the reduced closure, together with a scheme-theoretic factorization
through the maximal domain and the fixed-point equation, which the
source does not state.
