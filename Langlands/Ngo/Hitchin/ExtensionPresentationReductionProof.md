# From the geometric inputs to a smooth presentation

`Langlands.Ngo.Hitchin.extensionPresentationReduction` proves
`ExtensionPresentationReductionStatement`. The proof assumes the three
geometric inputs stated there. Let `P` be the bundle on a smooth
surjective chart `U` for `J`-bundles and let `Q` be its extension to `K`.
Fix a test `K`-bundle over `T`. The argument produces a scheme over `T`
representing the point fibre of `Q` and checks the required properties
of its structure map.

## Size of the chart and representation of the fibre

`BunAlong.chart_lft` works on each member `W` of the affine cover of `U`.
By spreading, `P` on `W` comes from a bundle on a locally finite type
parameter scheme `V` over the field. The resulting fibre of the original
presentation is represented by a scheme `Y` smooth over `V`. The
identifying isomorphism factors `W → U` through `Y` by
`PresentationFiber.factor`. Since the composite is an open immersion,
`locallyOfFiniteType_of_comp` shows that `W → Y` is locally of finite
type. Composition and locality on the source give the result for `U`.

In `BunAlong.represented`, pull `Q` and the test bundle back to `U × T`
over the field. Apply the scheme diagonal hypothesis to their isomorphism
presheaf and use `pointFiberSchemeIso` to obtain the required representation
over `T`. The projection to `T` is locally of finite presentation by base
change from `U` over the field. Composing with the structure map of the
isomorphism scheme preserves this property.

## Surjectivity and smoothness

For a point `t` of `T`, pull the test bundle back to the spectrum of
an algebraic closure of its residue field. The geometric lifting hypothesis
supplies a `J`-reduction there. Take the entire fibre of the original
presentation over this reduction. Its universal point gives a comparison
of `J`-bundles, hence a comparison of the extended `K`-bundles by
`BunAlong.compare`. This defines a map from the original fibre to the new
one. Surjectivity for the original chart gives a point of the original
fibre, whose image lies over `t`. This proves `BunAlong.surjective`.

Finally `BunAlong.lifts` supplies infinitesimal lifts of chart points
with their isomorphisms, using the reduction lifting input and the
original presentation. Apply `PresentationFiber.smooth_of_lifts` with
the local finite presentation proved above.
