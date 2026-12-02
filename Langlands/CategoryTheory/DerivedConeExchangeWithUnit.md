# Exchanges of derived cones via their computation units

Take natural transformations `τ : F ⟶ G` and `τ' : F' ⟶ G'` of additive
functors between abelian categories with derived categories. A square
consists of additive functors `t` between their source categories and
`s` between their targets, with maps `F ⋙ s ⟶ t ⋙ F'` and
`G ⋙ s ⟶ t ⋙ G'` that commute with `τ` and `τ'`. Suppose that the derived
comparison functors `Lt` and `Ls` agree with `t` and `s` on localized
complexes by isomorphisms `γt` and `γs`. The functor `Ls` commutes with
integer shifts, and `γs.hom` respects those shifts.

`localizedConeTriangleExchange` first compares the localized triangle
mapped by `Ls` with the localization of the triangle mapped by `s`, then
applies the cone map of the square on complexes. Its projections are
the maps on the two vertices of the square and the induced map on the
mapping cone, each preceded by the appropriate component of `γs.hom`.

For `derivedConeTriangleExchangeWithUnit`, the source of `τ` admits
K-injective resolutions and the source of `τ'` is Grothendieck abelian.
On a K-injective representative `I` the construction applies the
localized exchange, the comparison `derivedConeTriangleUnit` at `t I`,
and the inverse of `γt` under the target cone functor. Localization
descends the result to a natural morphism
`derivedConeTriangle τ ⋙ Ls.mapTriangle ⟶ Lt ⋙ derivedConeTriangle τ'`.
This construction permits arbitrary `t` with the stated levelwise
comparison. If `t` preserves K-injectives, it agrees with
`derivedConeTriangleExchange`.

If the source of `τ` is also Grothendieck abelian,
`derivedConeTriangleExchangeWithUnit_comp_unit_app` proves that the
derived exchange commutes with the cone comparisons on every complex.
On K-injectives the calculation cancels the comparison isomorphisms.
Naturality along the functorial resolution map extends the equation
to every complex since `Lt`, and hence the levelwise functor after
localization, sends that resolution map to an isomorphism.
