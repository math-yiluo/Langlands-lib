# Forms defined by the pinned action

Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), §1.8, pp. 17–18, obtains the quasi-split endoscopic group by twisting the split group by the outer torsor. `Langlands.Ngo.PinnedForm` gives the construction for a based root datum `D` over a field `k`, a scheme `X` with structure map `f` to `Spec k`, and an étale right torsor `ρ` under the group of based automorphisms of `D`.

`relativePinnedAction` applies group scheme base change to `splitOuterAction`, the lift through the Chevalley pinning. `PinnedForm D f ρ` is the type of twists with this action. Its `bundle` is a group scheme over `X`. Each frame supplies a group isomorphism locally by `TwistedGroup.chartIso`. The transition rule retains the full pinned action.

`TwistedGroup.reindex` precomposes the multiplicative charts with an equivariant isomorphism of local models. `PinnedForm.pullback` uses this operation on the composition isomorphism for base change. Its equivariance is naturality of that isomorphism on pinned automorphisms. The resulting bundle is the base change of the original bundle by definition.

`PinnedForm.exists_of_descent` proves affine existence assuming `AffineTwistStatement`, `TwistMapStatement` and `GroupTwistStatement`. Affineness of the local model follows by pulling back affineness of the split group. `PinnedFormStatement` asserts separately that every such form is reductive and admits a relative Borel subgroup, using `GroupScheme.IsRelativeQuasiSplit`. `PinnedForm.exists_quasiSplit` combines this assertion with affine existence.
