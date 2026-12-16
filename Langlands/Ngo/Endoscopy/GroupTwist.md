# Twisting group schemes in étale frames

The quasi-split form attached to an outer torsor in Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), §1.8, pp. 17–18, uses automorphisms preserving the group structure. The following formulation also works for any discrete group acting on a group scheme over the base.

For a right étale torsor `ρ` under `D` and a left action `a` of `D` by group scheme automorphisms of `Y`, `Langlands.Ngo.TwistedGroup ρ a` gives a group scheme `bundle` and multiplicative coordinates over every test scheme with a frame. For a frame `e` and a constant `d`, the chart at `e d` sends `x` to the chart at `e` applied to `a d` acting on `x`. The charts are natural in the test scheme. `space` forgets the group structure, using `spaceAction` on the underlying scheme.

`pullback` transports the charts through the multiplicative slice adjunction. `restrict` evaluates a chart at the image of a frame under an equivariant map of torsors. This gives the action precomposed with the corresponding group homomorphism. `chartIso` lifts the isomorphism of schemes over a frame to an isomorphism of group schemes. The point formula `chartIso_apply` reduces multiplicativity to that of the pulled-back chart.

`GroupTwistStatement` is the additional descent assertion for group laws. Assuming `TwistMapStatement`, every `TwistedSpace` for the underlying action admits a group object structure on its given bundle making all charts multiplicative. `TwistedGroup.exists_of_descent` combines this assertion with `AffineTwistStatement` and `TwistMapStatement`. For affine `Y` it first chooses an affine twisted space, then equips it with the supplied group law and bundles its charts as multiplicative equivalences.
