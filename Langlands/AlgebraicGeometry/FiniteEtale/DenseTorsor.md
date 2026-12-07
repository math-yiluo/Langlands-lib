# Finite geometric torsors detected on a dense set of points

Throughout, `S` is a scheme, `G` a group and `Q : Action (Cover S) G` a finite
étale cover of `S` with an action of `G` by deck transformations.

## Pullback of the action

`pullbackAction_ρ_hom_left_fst` and `pullbackAction_ρ_hom_left_snd` say that for
`f : S' ⟶ S` the deck transformation of `g` on the pulled-back cover
`((pullbackFunctor f).mapAction G).obj Q` is the base change of the deck
transformation of `g` on `Q`. It commutes with the first projection to `Q` and
fixes the second projection to `S'`.

`pullbackAction_comp_ρ_iff` takes two morphisms `a b : T ⟶ pullback Q.V.obj.hom f`
with the same composite to `S'`. Then `a` followed by the pulled-back deck
transformation of `g` equals `b` exactly when the composites of `a` and `b` with
the first projection are related by the deck transformation of `g` on `Q`. The
proof checks both projections with `pullback.hom_ext`.

## Torsors detected on a dense set

From here on `S` is locally Noetherian, `G` is finite and `W` is a set of points
of `S`.

`IsFreeTransitiveOver Q W` is the following condition. Let `Ω` be an
algebraically closed field and let `a b : Spec Ω ⟶ Q.V.obj.left` be two geometric
points of the cover with the same image in `S`, and suppose that this image (the
image of the closed point) lies in `W`. Then exactly one `g : G` satisfies
`a ≫ (Q.ρ g).asHom.hom.left = b`. So `G` acts freely and transitively on each
geometric fibre of `Q` over a point of `W`.

`isFiniteGeometricTorsor_connectedComponent` takes a point `x` of `S` and has
three hypotheses: some point of the connected component of `x` lies in `W`;
every point of `W` lies in the image of `Q.V.obj.hom`; and
`IsFreeTransitiveOver Q W`. It concludes that the restriction of `Q` to the open
subscheme `connectedComponentOpen S x` is a finite geometric `G`-torsor. That
open subscheme is connected and locally Noetherian. The proof picks a point `y`
of the component lying in `W` and the geometric point `s` of the component given
by an algebraic closure of the residue field at `y`. The restricted cover is
nonempty, since `y` lies in the image of `Q`. By the library criterion
`isFiniteGeometricTorsor_of_fiber`, it suffices that `G` acts simply transitively
on the fibre over `s`. Two points of that fibre are two morphisms to the
pullback over `s`, and their composites to `Q` lie over `y ∈ W`. So
`IsFreeTransitiveOver` gives a unique group element, and
`pullbackAction_comp_ρ_iff` transfers it to the restricted cover.

`isFiniteGeometricTorsor_of_dense` has the hypotheses `Dense W`, surjectivity of
`Q.V.obj.hom` over `W` and `IsFreeTransitiveOver Q W`. It concludes that `Q`,
viewed as an étale `G`-cover through `coverToEtale S`, is a finite geometric
`G`-torsor over `S`. In a locally Noetherian scheme every connected component is
open (`connectedComponentOpen`), so a dense set meets it, and the previous
theorem applies to each component. Two parts of the torsor condition are then
checked on `S` itself, and the finite étale part holds for `Q` from the start.

* Surjectivity: a point `x` of `S` is the image of the point of the restricted
  cover over `x` in its component, mapped by the first projection.
* Simple transitivity on a geometric fibre: the two geometric points `a` and
  `b`, with a common image in `S`, factor through the component of that image
  point, because the spectrum of a field has one point. The lifted points of
  the restricted cover over that component are related by a unique group
  element, which again transfers through `pullbackAction_comp_ρ_iff`.

## Smooth models over a discrete valuation ring

`isFiniteGeometricTorsor_of_smooth_generic` takes a discrete valuation ring `O`
with fraction field `K` and a smooth morphism `f : 𝒳 ⟶ Spec O`. Its generic
fibre is given by a pullback square `IsPullback j p f (Spec.map (algebraMap O K))`
with `j : X ⟶ 𝒳` and `p : X ⟶ Spec K`. It also takes a finite group `G` and a
finite étale `G`-cover `Q` of `𝒳`, with two hypotheses: every point in the range
of `j` lies in the image of `Q.V.obj.hom`, and `IsFreeTransitiveOver Q (Set.range j)`.
Then `Q` is a finite geometric `G`-torsor over `𝒳`. The model is locally
Noetherian (`isLocallyNoetherian_of_smooth_trait`). The range of `j` is dense,
since a smooth morphism is flat and locally of finite presentation, hence
universally open (`TraitModel.dense_range_of_isPullback`). Then
`isFiniteGeometricTorsor_of_dense` applies.

Both hypotheses concern only the points and geometric points over the generic
fibre. This is the form in which the theorem extends a torsor structure from
the generic fibre of a smooth model to the whole model.
