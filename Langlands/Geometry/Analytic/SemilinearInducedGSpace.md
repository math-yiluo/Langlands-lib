# Open-subgroup induction in the category of continuous semilinear actions

## Setting

`K` is a complete ultrametric field in universe `u`, `G` is a
topological group in universe `z`, and `H` is a subgroup of `G` with
the subspace topology. `X` is an object of
`K.CompatibleAnalyticCategory.{u, max z v}`, the localized category of
compatible affinoid atlas presentations over `K`, and
`ρ : H →* Aut (withField K X)` is an action of `H` on `X` by
automorphisms of `SpaceOverField`, the category of analytic spaces over
varying fields. Two hypotheses on these data are used throughout:

* `hX`: the underlying space of `withField K X` is Hausdorff;
* `hρ`: `IsContinuousSemilinearAction ρ`, the probe condition of
  `SemilinearAnalyticContinuity`, for the subspace topology on `H`.

`SemilinearGSpace G`, defined in `SemilinearEquivariantEtaleSite`, is
the full subcategory of `Action SpaceOverField G` on the actions whose
underlying space is Hausdorff and whose homomorphism to the
automorphism group satisfies `IsContinuousSemilinearAction`.
`SemilinearGSpace.res ν` is restriction of the action along a
continuous homomorphism `ν`. Write `ι : H →ₜ* G` for the inclusion of
the subgroup.

The declarations after `originalGSpace` take three more data:

* `χ : G →* Aut (op K)`, a specified action of `G` on the opposite
  field object;
* `hH`: `H` is open in `G`;
* `hχ`: for every `h : H` the field component
  `fieldProjection.map (ρ h).asIso.hom` of `ρ h` is `χ h`.

`inducedAction H X χ ρ hχ`, defined in `SemilinearInducedSpace`, is the
action of `G` on the disjoint union over `G ⧸ H` of the copies of `X`
twisted by `χ`; `originalAction H X ρ` is `ρ` as an object of
`Action SpaceOverField H`; and `unit H X χ ρ hχ` is the `H`-equivariant
arrow, with identity field map, from `originalAction H X ρ` to the
restriction of `inducedAction H X χ ρ hχ` to `H`.

## Declarations

`originalGSpace H X ρ hX hρ` is the object of `SemilinearGSpace H` with
action `originalAction H X ρ`; its two properties are `hX` and `hρ`.

`inducedGSpace H X ρ hX hρ χ hH hχ` is the object of
`SemilinearGSpace G` with action `inducedAction H X χ ρ hχ`. Its
underlying space is Hausdorff by `t2Space_inducedPoints` of
`SemilinearInducedPoints`, which uses `hX`, and its continuity is
`isContinuousSemilinearAction_inducedAction` of
`SemilinearInducedContinuity`, which uses `hH` and `hρ`.

`continuousUnit H X ρ hX hρ χ hH hχ` is the arrow of
`SemilinearGSpace H` from `originalGSpace H X ρ hX hρ` to
`(SemilinearGSpace.res ι).obj (inducedGSpace H X ρ hX hρ χ hH hχ)`
whose underlying arrow of actions is `unit H X χ ρ hχ`.

`continuousEquivariantHomEquiv H X ρ hX hρ χ hH hχ Y`, for an object
`Y` of `SemilinearGSpace.{u, max z v} G` over an arbitrary complete
ultrametric field, is a bijection from the arrows
`inducedGSpace H X ρ hX hρ χ hH hχ ⟶ Y` of `SemilinearGSpace G` to the
set of arrows `f : originalGSpace H X ρ hX hρ ⟶
(SemilinearGSpace.res ι).obj Y` of `SemilinearGSpace H` that satisfy,
for every `g : G`, the equation in the opposite category of fields

`(χ g).asIso.hom ≫ fieldProjection.map f.hom.hom =
fieldProjection.map f.hom.hom ≫ fieldProjection.map (Y.obj.ρAut g).asIso.hom`,

that is, the field component of `f` intertwines `χ g` with the field
component of the operator of `g` on `Y`. For `g` in `H` this equation
follows from the equivariance of `f` and `hχ` by applying
`fieldProjection`; the subtype requires it for every `g : G`. The
bijection is
`equivariantHomEquiv` of `SemilinearInducedUniversal` for the
underlying arrows of `SpaceOverField`; since `SemilinearGSpace` is a
full subcategory, the equivariant arrows of actions are the arrows of
`SemilinearGSpace`, and the two inverse laws are those of
`equivariantHomEquiv`.

`continuousEquivariantHomEquiv_apply` proves that the arrow underlying
the image of `p : inducedGSpace H X ρ hX hρ χ hH hχ ⟶ Y` is
`continuousUnit H X ρ hX hρ χ hH hχ ≫ (SemilinearGSpace.res ι).map p`.

## Scope

The module does not state the bijection as an adjunction between
restriction and an induction functor, and it defines induction on
objects only, not on arrows of `SemilinearGSpace H`. The universal
property is relative to the specified action `χ`: it describes only
the arrows from `X` whose field component satisfies the displayed
equation for every `g : G`, and the module proves no universal
property among all `H`-equivariant arrows to restrictions of
`G`-spaces. It does not prove naturality of the bijection in `Y`
beyond the formula of `continuousEquivariantHomEquiv_apply`, and it
does not prove that the induced object is independent of the chosen
coset representatives or of `χ`. The continuity condition is the probe
condition of `SemilinearGSpace`; the module does not compare it with
continuity of the homomorphism to the automorphism group for the
topology defined by compact analytic domains.

## Source

V. G. Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*
(unfinished manuscript, 1996), §1.1, pp. 1–2, assumes all analytic
spaces Hausdorff, defines a continuous action of a topological group
on an analytic space through the topology on the automorphism group
given by compact analytic domains, analytic functions on them and
positive bounds, and calls an analytic space with a continuous action
of `G` a `G`-space and an equivariant morphism a `G`-morphism.
Construction 1.1.2, p. 2 (PDF p. 2), takes an open subgroup `H` of a
topological group `G` and an `H`-space `X` and asserts that there is
an `H`-morphism `f : X → X'` to a `G`-space `X'`, unique up to a
canonical isomorphism, such that every `H`-morphism from `X` to a
`G`-space `Y` extends uniquely to a `G`-morphism `X' → Y`; `X'` is the
disjoint union of copies `X_i` of `X` indexed by `G/H`, an element `g`
with `g g_i = g_j h` acts from `X_i` to `X_j` by `f_j h f_i^{-1}`, and
the extension of `ϕ` is `g_i ϕ f_i^{-1}` on `X_i`.

The manuscript does not specify the field components of the
identifications `f_i` or an action of `G` on the ground field. This
module takes the action `χ` of `G` on the ground field as data, uses
the copies twisted by `χ` of `SemilinearInducedSpace`, and proves the
universal property for the `H`-morphisms whose field component
satisfies the intertwining equation for `χ`. The Hausdorff property
and the continuity of the induced action are part of the assertion
that `X'` is a `G`-space, for which the construction gives no
argument; for the twisted copies and the probe condition they are
proved in `SemilinearInducedPoints` and `SemilinearInducedContinuity`.
The topology on the automorphism group
is also defined in V. G. Berkovich, *Vanishing cycles for formal
schemes*, Invent. Math. 115 (1994), §6, printed pp. 557–558 (PDF
pp. 19–20), under the same Hausdorff hypothesis, with the remark
before Proposition 6.1 on printed p. 558 that for each datum `ε`
defining a basic subgroup there is a datum `δ ≤ ε` that is the infimum
of data defined by triples of an affinoid domain, an analytic function
on it and a positive number; the probe condition of the Library tests
such triples. The manuscript is the literature entry
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`
(folder SHA-256
`e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`, PDF
SHA-256
`91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`).
