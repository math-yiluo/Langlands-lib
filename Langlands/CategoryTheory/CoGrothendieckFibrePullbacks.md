# Pullbacks of fibre squares in the CoGrothendieck construction

All declarations are in the namespace `Langlands.CategoryTheory.CoGrothendieck`.
The module builds only on Mathlib.

## Setting

Let `𝒮 : Type u₁` be a category with morphisms in universe `v₁`, and let
`F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{v₂, u₂}` be a pseudofunctor, that is, a
contravariant pseudofunctor from `𝒮` to categories. For `s : T ⟶ S` in `𝒮`
write \(s^*\) for the reindexing functor `(F.map s.op.toLoc).toFunctor` from
the fibre `F.obj ⟨op S⟩` to the fibre `F.obj ⟨op T⟩`.

Mathlib's `Pseudofunctor.CoGrothendieck F`, written `∫ᶜ F`, has as objects
the pairs \((S, X)\) of an object `S` of `𝒮` and an object `X` of the fibre
over `S`. A morphism \((T, X) \to (S, V)\) is a pair \((s, \alpha)\) of
`s : T ⟶ S` and a morphism \(\alpha : X \to s^*V\) of the fibre over `T`.
The functor `ι F S` includes the fibre over `S` into `∫ᶜ F`: it sends `V` to
\((S, V)\) and a fibre morphism `f` to the morphism with base the identity
of `S` and fibre component `f` followed by the unit comparison
`(F.mapId ⟨op S⟩).inv`.

## Results

`mk_comp_ι_map s α f` computes a composite. Let `s : T ⟶ S`, let `X` be an
object of the fibre over `T`, let `f : V ⟶ U` be a morphism of the fibre
over `S`, and let \(\alpha : X \to s^*V\). Then the composite of
\((s, \alpha) : (T, X) \to (S, V)\) with `(ι F S).map f` is
\((s, \alpha \circ s^*f)\), where \(\alpha \circ s^* f\) is \(\alpha\)
followed by \(s^*f\).

`isPullback_ι_map w h` is the main result. Let `p₁ : P ⟶ V`, `p₂ : P ⟶ W`,
`f : V ⟶ U`, `g : W ⟶ U` be morphisms of the fibre over `S` with
`w : p₁ ≫ f = p₂ ≫ g`. Suppose `h`: for every object `T` and every morphism
`s : T ⟶ S` of `𝒮`, the square \(s^*p_1, s^*p_2, s^*f, s^*g\) is a pullback
square in the fibre over `T`. Then the images `(ι F S).map p₁`,
`(ι F S).map p₂`, `(ι F S).map f`, `(ι F S).map g` form a pullback square
in `∫ᶜ F`. There are no other hypotheses: neither the fibres nor `∫ᶜ F` are
assumed to have pullbacks.

## Proofs

For `mk_comp_ι_map`, the definition of composition in `∫ᶜ F` gives base
`s ≫ 𝟙 S` and fibre component \(\alpha\), then \(s^*\) of the fibre
component of `(ι F S).map f`, then the composition comparison
`(F.mapComp _ _).inv`. The right unit law of `∫ᶜ F`, applied to the
Cartesian arrow \((s, 1) : (T, s^*U) \to (S, U)\), says that \(s^*\) of the
unit comparison followed by the composition comparison is the transport
along the equality `s ≫ 𝟙 S = s`. Functoriality of \(s^*\) splits off
\(s^*f\), and `Hom.ext` concludes.

For `isPullback_ι_map`, let \(a : Z \to (S, V)\) and \(b : Z \to (S, W)\)
have equal composites to \((S, U)\), with \(Z = (T, X)\), \(a = (s, \alpha)\)
and \(b = (t, \beta)\). By `mk_comp_ι_map` the two composites are
\((s, \alpha \circ s^*f)\) and \((t, \beta \circ t^*g)\). Comparing bases
gives `s = t`, and then the fibre components agree:
\(\alpha \circ s^*f = \beta \circ s^*g\). The pullback property of the
reindexed square along `s` gives a unique \(\gamma : X \to s^*P\) with
\(\gamma \circ s^*p_1 = \alpha\) and \(\gamma \circ s^*p_2 = \beta\). The
morphism \((s, \gamma)\) is a lift by `mk_comp_ι_map`. A second lift
\((r, \mu)\) has `r = s` by comparing bases after composing with
`(ι F S).map p₁`, and \(\mu = \gamma\) by the uniqueness in the fibre over
`T`. This existence and uniqueness of lifts is the private lemma
`exists_unique_lift`; `PullbackCone.IsLimit.mk` turns it into the limit
property.

## Provenance

Derived from Mathlib's definition of `Pseudofunctor.CoGrothendieck`. In
terms of fibred categories: a morphism into an object of the fibre over
`S` with base `s` is the same as a morphism of the fibre over the source of
`s` into the reindexed object, so a cone over the image of a fibre cospan
with base `s` is a cone in that fibre over the reindexed cospan. The
Library uses the result for `SpaceOverField`, the CoGrothendieck
construction of scalar extension of analytic spaces, in
`Langlands.Geometry.Analytic.CompatibleGroundFieldExtensionPullbacks`.
