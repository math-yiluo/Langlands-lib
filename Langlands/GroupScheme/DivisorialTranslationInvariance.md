# Invariance of the transported divisor

## Setting

Let `k` be a field and `S = Spec k`. Let `G` be a group scheme over `S`
with smooth structure morphism and connected underlying space. Let `Z`
be an integral separated scheme over `S` and
`B : GroupTranslationChart G Z` a common nonempty open chart of `G` and
`Z`. As in `Langlands.GroupScheme.GroupTranslationChart`, the maximal
self-translation `G ×ₖ Z ⇢ Z` extending left multiplication on the chart
has domain `B.domainOver B`, with open immersion `B.domainInclusion B`
into `G.X ⊗ Z` and morphism `B.actionHom B` to `Z`.

Smoothness and connectedness of `G` are used throughout. The group is
geometrically connected, so the projection `G ×ₖ Z ⟶ Z` is smooth with
geometrically integral fibers
(`modelProjection_geometricallyIntegral`). Each fiber therefore has a
unique generic point: for a point `z` of `Z`,
`fiberGenericPoint (snd G.X Z).left z` (module
`Langlands.AlgebraicGeometry.IntegralFiberGenericPoint`) is the generic
point of the fiber of the projection over `z`. For a group with several
components the fiber would have several generic points and the
statements below would not make sense.

## Definedness over a height-one point

`action_defined_above_height_one`. Assume in addition that `Z` is proper
over `k`. Let `z` be a point of `Z` whose local ring is integrally
closed and of Krull dimension one. Then the generic point of the fiber
of `G ×ₖ Z ⟶ Z` over `z` lies in the maximal translation domain.

For the proof, the local ring of `Z` at `z` is a discrete valuation
ring. The projection is flat and the local ring of the fiber at its
generic point is a field, so the local ring of `G ×ₖ Z` at that generic
point is a discrete valuation ring
(`isDiscreteValuationRing_stalk_of_flat_fibre_field`). A rational map
from an integral scheme to a proper `k`-scheme is defined at every point
whose local ring is a valuation ring
(`rationalMap_mem_domain_of_proper_of_valuationRing`, both in
`Langlands.AlgebraicGeometry.RationalMapDivisorExtension`).

## `TranslationDivisorInvariant`

`inverseTranslationPair B : B.domainOver B ⟶ G.X ⊗ Z` is the morphism
`(g, x) ↦ (g⁻¹, g · x)` on the maximal domain.

For `G`, `Z` and `B` as in the setting, with `Z` integral and separated
and not assumed proper, `TranslationDivisorInvariant B` is the
proposition: there are a point `z` of `Z` and a point `u` of the maximal
domain `B.domainOver B` such that

- the local ring of `Z` at `z` has Krull dimension one,
- `B.domainInclusion B` sends `u` to the generic point of the fiber of
  `G ×ₖ Z ⟶ Z` over `z`, and
- `inverseTranslationPair B` sends `u` to that same generic point.

So translation is defined at the generic point of `G × {z}`, and the
pair `(g⁻¹, g · x)` maps this generic point to itself. In particular
the value of the translation at this point is `z`: generically, the
group translates the closure of `z` into itself.

## `divisorialTranslation_invariant`

Let `Y` be an integral scheme over `S` with a chart
`A : GroupTranslationChart G Y`, and let
`d : DivisorialTranslationData G A` (module
`Langlands.GroupScheme.DivisorialTranslationTransport`). Thus `d.target`
is a proper normal integral separated model with chart `d.chart`, and
`d.point` is a point of the maximal domain of the translation
`G ×ₖ Y ⇢ d.target` at which `G ×ₖ Y` has a discrete valuation local
ring, lying over a nongeneric point of `Y`, with value `z` of height
one. Then `divisorialTranslation_invariant` proves
`TranslationDivisorInvariant d.chart`, with this `z`.

Proof. Write `x` for the image of `d.point` in `G ×ₖ Y`, and `Z` for
`d.target`.

1. By `action_defined_above_height_one`, the generic point `ξ` of
   `G × {z}` lies in the maximal domain of the self-translation of `Z`.
2. In `G ×ₖ (G ×ₖ Y)`, let `w` be the generic point of the fiber of the
   second projection over `x`. Since `x` has a discrete valuation local
   ring and lies over a nongeneric point `π(x)` of `Y`, it is the
   generic point of a component of its fiber over `Y`, and `w` is also
   the generic point of the fiber of `G ×ₖ G ×ₖ Y ⟶ Y` over `π(x)`
   (`fiberGenericPoint_comp`).
3. The automorphism `σ : (g, h, y) ↦ (g⁻¹, g h, y)` of the triple
   product is an involution over `Y`. It therefore fixes the generic
   point `w` of the integral fiber over `π(x)`.
4. Evaluate at the residue field of `w`, with coordinates `(g, h, y)`.
   Translation of `(h, y)` to `Z` is defined, since `(h, y)` is `x`.
   Translation of `(g, h · y)` in `Z` is defined by step 1, since this
   pair is `ξ`. Translation of `(g h, y)` to `Z` is defined by step 3,
   since `σ(w) = w` projects to `x`. The composition law
   `action_mul_of_defined` of
   `Langlands.GroupScheme.RationalTranslationLaws` gives
   `g · (h · y) = (g h) · y`.
5. Hence the pair `(g⁻¹, g · (h · y))` is the image of `σ(w) = w` under
   `id × translation`, which is `ξ`. This is the third condition, for
   the point `u` of the maximal domain lying over `ξ`.

## `translation_preserves_divisor_closure`

Let `z` be a point of `Z` and `u` a point of `B.domainOver B` such that
`B.domainInclusion B` sends `u` to the generic point of the fiber over
`z`, and `inverseTranslationPair B` and `B.domainInclusion B` agree at
`u`. Let `v` be any point of the maximal domain whose second coordinate
lies in the closure of `z`. Then the value of the translation at `v`
lies in the closure of `z`.

For the proof, the value of the translation at `u` is `z`. The
projection is flat, so the specialization from `z` to the second
coordinate of `v` lifts to a point over `z` specializing to the image of
`v`. The generic point of the fiber over `z` specializes to that point,
so `u` specializes to `v` in the open domain. Translation is continuous,
so `z` specializes to the value at `v`.

## Source

J. S. Milne, *A Proof of the Barsotti–Chevalley Theorem on Algebraic
Groups*, [arXiv:1311.6060v2](https://arxiv.org/abs/1311.6060v2), §4,
proof of Proposition 4.1, p. 8. For a group variety over an
algebraically closed field and a normal complete model, Milne obtains a
divisor `D` as the image of a boundary component under `G × X ⇢ X`,
shows by `g · (h · y) = (g h) · y` that the rational action restricts to
`D`, and observes that `(g, x) ↦ (g⁻¹, g · x)` is a birational
involution of `G × D`.

The statements here are derived from that passage. They hold over an
arbitrary field, replace the divisor by the generic point of the product
over a height-one point, and record the involution as an equality of
scheme points of `G ×ₖ Z`.
