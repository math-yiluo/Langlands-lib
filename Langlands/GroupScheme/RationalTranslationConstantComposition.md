# Composition with a constant inner translation

## Setting

Let `k` be a field and write `S = Spec k`. Let `G` be a group scheme
over `S` whose structure morphism is smooth and whose underlying space
is connected. Let `X` be a scheme over `S` that is integral and
separated, and let `A : GroupTranslationChart G X` be a chart: a nonempty
scheme `A.U` over `S` with open immersions `A.toGroup : A.U ⟶ G.X` and
`A.toModel : A.U ⟶ X`.

The module `Langlands.GroupScheme.GroupTranslationChart` attaches to `A`
the rational map `G ×ₖ X ⇢ X` induced by left multiplication of `G` on
the chart: on the points `(g, u)` with `u` in the chart and `g · u` in
the chart it is `(g, u) ↦ g · u`. Since `G ×ₖ X` is integral and `X` is
separated, this rational map has a largest domain of definition. The
definitions `A.domainOver A`, `A.domainInclusion A : A.domainOver A ⟶
G.X ⊗ X` and `A.actionHom A : A.domainOver A ⟶ X` are this maximal
domain as a scheme over `S`, its open immersion into the product, and
the translation morphism on it. For a scheme `T` over `S`, a pair
`(g, x)` with `g : T ⟶ G.X` and `x : T ⟶ X` is *defined* when
`lift g x : T ⟶ G.X ⊗ X` factors through `A.domainInclusion A`. The
factorization `w` is unique, and `w ≫ A.actionHom A` is the *value* of
the translation at `(g, x)`.

## `ConstantTranslationCompositionStatement`

`ConstantTranslationCompositionStatement A` is the following
proposition. Let `T` be a scheme over `S` with nonempty underlying
space. Let `g : T ⟶ G.X` and `x : T ⟶ X` be morphisms over `S`, and let
`h : 𝟙_ (Over S) ⟶ G.X` be a `k`-point of `G`. Write `h_T = toUnit T ≫ h`
for the constant `T`-point with value `h`. Suppose that

- `(h_T, x)` is defined, by `w₁ : T ⟶ A.domainOver A` with
  `w₁ ≫ A.domainInclusion A = lift h_T x`, and
- `(g, h · x)` is defined, by `w₂ : T ⟶ A.domainOver A` with
  `w₂ ≫ A.domainInclusion A = lift g (w₁ ≫ A.actionHom A)`.

Then `(g * h_T, x)` is defined, by some `w₃ : T ⟶ A.domainOver A` with
`w₃ ≫ A.domainInclusion A = lift (g * h_T) x`, and it has the same
value: `w₃ ≫ A.actionHom A = w₂ ≫ A.actionHom A`.

So the inner group element is a fixed `k`-point, while the outer group
element `g` and the point `x` vary over an arbitrary nonempty test
scheme. The conclusion gives both definedness of the translation by the
product and the equality `(g · h) · x = g · (h · x)`.

The theorem `action_mul_const` proves
`ConstantTranslationCompositionStatement A` for every chart `A` in this
setting.

## Proof of `action_mul_const`

Let `X₀ ⊆ X` be the open of points `x'` with `(h, x')` defined, and let
`F ⊆ G ×ₖ X₀` be the open of pairs `(g', x')` with `(g', h · x')`
defined. Both are pullbacks of the open immersion `A.domainInclusion A`.
Right multiplication by `h` in the group coordinate is an automorphism
of `G ×ₖ X`, so `(g', x') ↦ (g' · h, x')` is an open immersion
`u : F ⟶ G.X ⊗ X`. On `F` there is the morphism `(g', x') ↦ g' · (h · x')`.

The hypotheses give a morphism `T ⟶ F`. Since `T` is nonempty, `F` is
nonempty. The product `G ×ₖ X` is integral (`modelProduct_integral`),
so the nonempty open `u(F)` is dense in it and `F` is integral.
Therefore the generic point of `F` maps under `u` into the maximal
domain. At this generic point all three translations are defined: by
`h`, then by `g'`, and by the product `g' · h`. The composition law
`action_mul_of_defined` of
`Langlands.GroupScheme.RationalTranslationLaws` gives
`(g' · h) · x' = g' · (h · x')` there.

Thus the partial map with domain `u(F)` and value `g' · (h · x')` agrees
with the maximal translation on a common dominant test. By
`rationalMap_eq_of_common_dominant_test` of
`Langlands.AlgebraicGeometry.RationalMapOpenRepresentative` the two
define the same rational map. Maximality of the domain
(`exists_lift_maximal_domain_of_open`) then gives a morphism
`F ⟶ A.domainOver A` over `u` with value `g' · (h · x')`. Composing it
with `T ⟶ F` yields `w₃`.

## `action_faithful`

`action_faithful` is about the same chart-induced translation. Let
`g : 𝟙_ (Over S) ⟶ G.X` be a `k`-point of `G` and `V` a nonempty open of
`X`, with inclusion `V ⟶ X` over `S`. Suppose that the pair
`(g, V ⟶ X)` is defined, by `w : V ⟶ A.domainOver A` with
`w ≫ A.domainInclusion A = lift (toUnit V ≫ g) (V ⟶ X)`, and that its
value `w ≫ A.actionHom A` equals the inclusion `V ⟶ X` as a morphism of
schemes over `S`. Then `g = 1`.

In words: a `k`-point of `G` whose translation is defined on all of a
nonempty open of the model and restricts there to the identity is the
unit. The hypothesis that the translation comes from left multiplication
on the chart is essential, since a trivial action satisfies the other
hypotheses for every `g`.

For the proof, the generic point `t` of the chart `A.U` lifts to `V`
because `V` is dense in the integral scheme `X`, and it lifts along
`A.toGroup` after left multiplication by `g` because the chart is dense
in the integral scheme `G`. Call the second lift `b`, so `g · t = b` in
`G`. By `exists_lift_chart_product` the translation of `t` by `g` is
`b`, viewed in `X`. The hypothesis says it is `t`. The open immersion
`A.toModel` is a monomorphism, so `b = t` and `g · t = t` in the group.
Cancelling `t` shows that `g` is the unit after pullback to the function
field of the chart. This pullback is dominant onto `Spec k`, and `G` is
separated over `k` (`fieldSeparated`), so `g = 1`.

## Source

J. S. Milne, *A Proof of the Barsotti–Chevalley Theorem on Algebraic
Groups*, [arXiv:1311.6060v2](https://arxiv.org/abs/1311.6060v2), §4.
Definition 4.2(b), p. 7, requires of a rational action that when `h · x`
and `g · (h · x)` are defined, `(g h) · x` is defined and equal to
`g · (h · x)`. Lemma 4.3, p. 7, obtains this from a regular action on a
dense open. The proof of Proposition 4.1, pp. 7–8, applies it to the
action of `G` on a compactification of itself that extends left
multiplication, which is faithful.

The proposition here is derived from that axiom and differs from it: the
base field is arbitrary, the action is the maximal extension of left
multiplication on a common open chart of `G` and the model, the inner
element is a `k`-point, and the outer element and the point range over a
nonempty test scheme. `action_faithful` is the corresponding form of
faithfulness of left multiplication.
