# Affineness of a subgroup fixing a rational translation point

## Setting

Let `k` be an algebraically closed field and `S = Spec k`. Let `G` be a
group scheme over `S` with smooth structure morphism and connected
underlying space. Let `X` be a scheme over `S` that is integral,
separated and locally of finite type, and let
`B : GroupTranslationChart G X` be a common nonempty open chart of `G`
and `X`. As in `Langlands.GroupScheme.GroupTranslationChart`, the
maximal translation `G ×ₖ X ⇢ X` extending left multiplication on the
chart has domain `B.domainOver B`, with open immersion
`B.domainInclusion B` into `G.X ⊗ X` and morphism `B.actionHom B` to
`X`.

## `RationalFixedStabilizerAffineStatement`

`RationalFixedStabilizerAffineStatement B` is the following proposition,
for `k`, `G`, `X` and `B` as above. Let `H` be a group scheme over `S`
with smooth structure morphism and connected underlying space, and let
`i : H ⟶ G` be a homomorphism that is a closed immersion
(`IsClosedSubgroup i`). Let `x : 𝟙_ (Over S) ⟶ X` be a `k`-point of `X`
and `b : H.X ⟶ B.domainOver B` a morphism over `S` with

- `b ≫ B.domainInclusion B = lift i.hom.hom (toUnit H.X ≫ x)`, and
- `b ≫ B.actionHom B = toUnit H.X ≫ x`.

So `b` lifts the whole morphism `h ↦ (i(h), x)`, that is `H × {x}`, into
the maximal translation domain, and translation has constant value `x`
on it. These are identities of scheme morphisms from `H`, not only
conditions on rational points. Then the structure morphism of `H` is
affine (`IsAffineHom H.X.hom`).

Local finite type of `X` over `k` is a hypothesis of the proposition; it
is an instance argument of `RationalFixedStabilizerAffineStatement`. It
cannot be dropped from the proof: the fixed-point theorem below needs a
Noetherian affine neighborhood of `x`.

The theorem `isAffineHom_of_fixedTranslation` proves
`RationalFixedStabilizerAffineStatement B`.

## Proof of `isAffineHom_of_fixedTranslation`

The proof applies `fixedPointActionAffineness` of
`Langlands.GroupScheme.FixedPointActionAffineness` to `H`, the model
`X`, the point `x`, and the following partial action. Let `D` be the
preimage of the maximal translation domain under `i × id : H ×ₖ X ⟶
G ×ₖ X`, an open of `H ×ₖ X`, and let `a : D ⟶ X` be the restriction of
the translation. The group `H` is quasi-compact over `k` by
`quasiCompact_of_smooth_connected`. The three hypotheses of that theorem
hold:

1. *Fixed point.* The lift `b` pulls back to a morphism `H ⟶ D` over
   `h ↦ (h, x)` with constant value `x`.
2. *Unit.* On a test where `(1, v)` lies in `D`, the value is `v`, by the
   unit law `action_unit` of
   `Langlands.GroupScheme.RationalTranslationLaws` for the ambient
   translation.
3. *Faithfulness near `x`.* Let `g` be a `k`-point of `H` that is
   defined on an open neighborhood `V` of `x` and acts there as the
   inclusion of `V`. Then the `k`-point `i(g)` of `G` has the same
   property for the ambient translation, and `V` is nonempty. By
   `action_faithful` of
   `Langlands.GroupScheme.RationalTranslationConstantComposition`,
   `i(g) = 1`. Since `i` is a monomorphism, `g = 1`.

## Source

J. S. Milne, *A Proof of the Barsotti–Chevalley Theorem on Algebraic
Groups*, [arXiv:1311.6060v2](https://arxiv.org/abs/1311.6060v2), §4,
proof of Proposition 4.1, pp. 8–9, together with Proposition 2.6, p. 4.
Milne works with varieties over an algebraically closed field. On p. 8
he forms the isotropy group `H` of a boundary point `P` for the rational
action of `G` on a complete model. On p. 9, in the case `H = G`, the
group fixes `P` and acts on the local ring at `P`. As in the proof of
Proposition 2.6, the representation on `O_P / m_P^n` is faithful for
some `n`, so `G` is affine. Proposition 2.6 is the statement that an
algebraic group acting faithfully with a fixed point is affine, proved
by the Krull intersection theorem on these jets.

The proposition here is derived from that argument and differs from it.
It applies to any smooth connected closed subgroup `H` with a
scheme-theoretic fixed lift, not only to the case `H = G`. The model is
an integral separated scheme locally of finite type with a group chart.
The implemented proof of `fixedPointActionAffineness` does not build the
representations on jets. It adapts the jet argument by applying it to
the anti-affine kernel of the affinization of `H`: this kernel acts
trivially on every jet at `x`, hence trivially near `x` by the Krull
intersection theorem, and so it is trivial by faithfulness.
