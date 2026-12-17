# Approximating a smooth commutative group by one with connected geometric fibres

`Langlands.CommGroupScheme.smoothConnectedSubalgebraDescent` proves
`SmoothConnectedSubalgebraDescentStatement`. The argument adapts the first
stages of `Langlands.AbelianScheme.SubalgebraDescentProof` and uses the
relative identity component to ensure connectedness over the smaller ring.

First, the structure map is quasi-compact. Over a quasi-separated base,
`quasiCompact_of_smooth_geometricallyConnected` deduces this from
`RelativeIdentityComponent.quasiCompact_of_residueFibers`. Each residue
fibre is a connected smooth group over a field, hence quasi-compact by
`quasiCompact_of_smooth_connected`. The affine base in the statement is
quasi-separated. The group is separated by `smoothConnectedSeparated`,
so its structure morphism is also quasi-separated.

Apply `schemeSubalgebraDescent` over the prime subring of `A`, then
`GroupScheme.subalgebraDescent` to obtain a commutative group over a
finitely generated subring. The structure map there is quasi-compact and
locally of finite presentation by base change from the first model. Its
pullback to `Spec A` is smooth by the comparison isomorphism. Applying
`smoothSubalgebraDescent` and enlarging the subring gives a smooth group
`K`. Finite generation over `ℤ` follows by transitivity at each step.

Finally `connectedModel` takes the relative identity component of `K`.
By `smoothStructure` this is an open subgroup which is smooth with
geometrically connected fibres. It inherits commutativity and its pullback
to `Spec A` represents the relative identity component of the pullback of
`K`. That pullback is isomorphic to the original group and so has connected
geometric fibres. The identity map then represents the same component.
The canonical isomorphism of the two representatives completes the proof.
