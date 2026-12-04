# Postcomposition of varying-field quasi-étale test objects

This module pulls sheaves on the compact-probe quasi-étale site of
`GroundFieldChangingQuasiEtaleSite`, and smooth semilinear quasi-étale
`G`-sheaves of `SemilinearCompactProbeSheaves`, back along an arrow
`f : X ⟶ Y` of `SpaceOverField`.

## The hypothesis on `f`

`QuasiEtaleTransfer f` is a property of `f` with two fields. For every arrow
`a : W ⟶ X`, `comp` asks that `a ≫ f` is `varyingFieldQuasiEtale` when `a` is.
`cancel` asks the converse: `a` is `varyingFieldQuasiEtale` when `a ≫ f` is.
The module does not derive either field from properties of `f`. The site and
sheaf functors take `hf : QuasiEtaleTransfer f` as an explicit hypothesis.

Both fields hold for a quasi-étale morphism `f` of `k`-analytic spaces
over a fixed field, in Berkovich's quasi-étale topology. Composites of
quasi-étale morphisms are quasi-étale (Lemma 3.1(i)). If `W` and `X` are
both quasi-étale over `Y`, then every `Y`-morphism `W → X` is quasi-étale
(Lemma 3.1(ii)). The module does not prove the matching statements for the
varying-field property `varyingFieldQuasiEtale`.

## Postcomposition on the untwisted sites

`quasiEtalePostcompose hf` sends a test object `U ⟶ X` of
`VaryingFieldQuasiEtaleSite X` to `U ⟶ X ⟶ Y`. It keeps the underlying arrow of
every morphism, as `quasiEtalePostcompose_obj_left` and
`quasiEtalePostcompose_map_left` state, so the functor is faithful.

Let `k : V ⟶ (quasiEtalePostcompose hf).obj U` be an arrow over `Y`.
`quasiEtaleLift hf k` is the source of `k`, made a test object over `X` by
the composite of `k` with the structure arrow of `U`. It is a test object
because of `cancel`. `quasiEtaleLiftHom` is the arrow from it to `U`.
`quasiEtaleLiftIso` identifies its image with `V`. `quasiEtaleLiftIso_hom_comp`
states that this identification followed by `k` is the image of
`quasiEtaleLiftHom`.

- `quasiEtalePostcompose_compatiblePreserving` proves that the functor is
  `CompatiblePreserving` for `varyingFieldQuasiEtaleTopology Y`, in every
  universe of types. Take two arrows `f₁`, `f₂` from a test object over `Y`
  into images that agree after the image arrows. Both factor through the lift
  of the source along `f₁`, and the lifted arrows agree after `g₁` and `g₂`.
  The restriction maps along the isomorphism `quasiEtaleLiftIso` are
  injective, so compatibility of the family over `X` gives the equality.
- `quasiEtalePostcompose_coverPreserving` proves `CoverPreserving`. A covering
  sieve over `X` is tested at a pullback arrow `g` into an image by applying
  the covering condition to `quasiEtaleLiftHom hf g`. The finite compact
  Hausdorff family it supplies maps into the source of `g` by the same
  underlying arrows. Its probe maps to underlying spaces are therefore
  unchanged.
- `quasiEtalePostcompose_isContinuous` combines the two by Mathlib's
  `Functor.isContinuous_of_coverPreserving`.
- `quasiEtalePostcompose_isCocontinuous` proves `IsCocontinuous`. A covering
  sieve on an image is tested at the image of an arrow `g` over `X`. Each
  member of the resulting finite family lifts to a test object over `X`,
  and the lifts map into `U` with the same underlying arrows and points.

## Equivariant arrows and twisted sites

Fix a group `G`, homomorphisms `ρX : G →* Aut X` and `ρY : G →* Aut Y`, and
`hρ : ∀ g, (ρX g).asIso.hom ≫ f = f ≫ (ρY g).asIso.hom`.
`twistedQuasiEtalePostcompose hf ρX ρY hρ` is the functor
`TwistedOver varyingFieldQuasiEtale ρX ⥤ TwistedOver varyingFieldQuasiEtale ρY`.
It postcomposes objects with `f`. It sends a twisted arrow covering the action
of `t : G` to the arrow with the same twist `t` and the same underlying arrow.
`hρ` is used exactly here. `ι_comp_twistedQuasiEtalePostcompose` states, by
`rfl`, that the functor restricts to `quasiEtalePostcompose hf` on ordinary
arrows.

`twistedQuasiEtaleSheafPullback hf ρX ρY hρ A` restricts sheaves on
`varyingFieldTwistedQuasiEtaleTopology ρY`, with values in a category `A`,
along this functor. The restricted presheaf is a sheaf for the following
reason. By `TwistedOver.isSheaf_iff_isSheaf_comp`, sheaves on a twisted site
are the presheaves whose restriction to the ordinary site is a sheaf. The
restriction along the ordinary postcomposition preserves sheaves because
that functor is continuous. `twistedQuasiEtaleSheafPullbackRestrictionIso`
identifies the pullback followed by `TwistedOver.restriction` with
`TwistedOver.restriction` followed by
`Functor.sheafPushforwardContinuous` along `quasiEtalePostcompose hf`. Its
components are identities.

## Smooth `G`-sheaves

Now give `G` a topology. `SemilinearActionLift.postcompose ρX ρY hρ l` turns
a semilinear lift `l` of the action on an arrow `a : W ⟶ X` into one on
`a ≫ f`. It uses the equivariance `hρ` alone and takes no quasi-étale
hypothesis. The subgroup, the action on `W` and the proof of continuity are
unchanged, and the equivariance of the new lift composes the equivariance of
`l` with `hρ`.

`isDiscrete_twistedQuasiEtalePostcompose_op_comp` proves that the restriction
of a presheaf that is discrete for `semilinearCompactLiftSystem ρY` is
discrete for `semilinearCompactLiftSystem ρX`, for a concrete category `A`.
An admissible lift on a compact test object over `X` restricted to an open
subgroup gives, by `SemilinearActionLift.postcompose`, an admissible lift on
its image. That lift acts on sections through the same twisted arrows. An
open subgroup fixing a section for the image lift fixes it for the original
one.

`semilinearQuasiEtaleGSheafPullback hf ρX ρY hρ A` is the resulting functor
`SemilinearQuasiEtaleGSheaf ρY A ⥤ SemilinearQuasiEtaleGSheaf ρX A`, the lift
of the sheaf pullback through the full subcategories of discrete sheaves.

## Relation to the source

Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*, §1.2,
printed and PDF p. 3, states that a morphism `φ : X'(G') → X(G)` of analytic
spaces with operators gives a morphism of quasi-étale sites. For a morphism
`Z(H) → X(G)` he writes `C(Z(H)/X(G))` for the category of morphisms
`Z(H) → V(G)` over `X(G)` with `V` quasi-étale over `X`. Its arrows are
commuting triangles between two such factorizations, and a sheaf `F` on
`X(G)` sends an arrow `V₁(G) → V₂(G)` to the restriction
`F(V₂(G)) → F(V₁(G))`. The inverse image `φ^*F` is the sheaf associated with
the presheaf whose value at a test object `U'(G') → X'(G')` is the colimit of
`F(V(G))` over the dual category `C(U'(G')/X(G))ᵒᵖ`.

In this module `X'` is the source `X` of `f`, Berkovich's `X` is the target
`Y`, `G' = G`, the acting-group homomorphism is the identity and `φ = f`.
Suppose that the composite `U' → X' → X` is quasi-étale. Then the identity
factorization `U' → U'` is an object of `C(U'(G')/X(G))`. It is initial
there, since the only arrow from it to a factorization `h : U' → V` is `h`
itself. It is therefore terminal in the dual category, and the colimit is the
value of `F` at `U'` with its composite structure arrow to `X`. This value is
the value of the restriction along postcomposition, which the module
implements on the Library's twisted compact-probe model. In that model the
restriction is already a sheaf, by the continuity of `quasiEtalePostcompose hf`
used in `twistedQuasiEtaleSheafPullback`. The module does not compare its
functors with Berkovich's inverse image on his sites, and it does not prove
that its pullback is exact or has an adjoint.

## Sources

V. G. Berkovich, *Vanishing cycles for formal schemes*, Invent. Math. 115
(1994), 539–571, registered as
`berkovich-1994-vanishing-cycles-formal-schemes`, SHA-256
`f4f7bc00cc46a0a5f72a69d7bbb220bce1d3ed9fd465aeda629f37dfc054bed1`, §3. The
definition of quasi-étale morphisms is on printed pp. 543–544 and Lemma 3.1
on printed p. 544 (PDF pp. 5–6).

V. G. Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*,
retained `Equish_1996` manuscript, §1.1, printed and PDF pp. 2–3, for
morphisms of spaces with operators, and §1.2, printed and PDF p. 3, for the
inverse image. Literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
folder SHA-256 `e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`,
PDF SHA-256 `91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.
