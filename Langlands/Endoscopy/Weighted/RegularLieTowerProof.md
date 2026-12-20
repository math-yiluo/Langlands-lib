# Proof of normalization over the regular graph

The torus of each tower has a unique reduction Haar measure by
`reductionHaar`. For this measure `TorusLieTower.evaluates_unique`
gives a unique vector of stable values. Evaluating the vector at the
distinguished node proves existence and uniqueness for `IsReductionValue`,
so the scalar chosen by `reductionValue` satisfies that test.

An arbitrary representative $X$ of the first parameter is regular.
Indeed the definition gives some regular representative in the same
orbit. The Levi Weyl element taking it to $X$ lifts to an ambient
root datum automorphism. The formula `weylPoint_root` then transports
nonvanishing on every root.

Suppose $w$ carries the transport of $X$ to the representative of the
second parameter. By `ToralChart.align` the transported point has a
chart with character coordinates $d\circ w$, where $d$ is the original
second chart. The regularity just proved and invertibility of the first
Weyl order give `CompatibleTori` by `toralCentralizers`. This argument
applies to every such $w$.

For matching measures, use their witness $w$ and apply
`pairedStableNormalization` in these aligned coordinates. The mass
of the positive subgroup in the second reduction measure is unchanged
by the coordinate change, by `reductionMass_trans`. The two reference
vectors therefore give the independently chosen reduction values at
the distinguished nodes. Both values scale by the same $a^{-1}$.

Conversely, the graph condition on the parameters supplies $w$ by
equality of the two second-side orbits. Given $a>0$, multiply both
reduction measures by $a$. They are Haar and have equal masses on
the positive subgroups, so `pairedReductionHaar` gives matching for
the aligned charts. Take the vectors for these new measures.
`TorusLieTower.evaluates_scale` yields the prescribed two scalars at
the distinguished nodes. Taking $a=1$ gives matching of the reference
values themselves.

Finally cancel the nonzero complex scalar $a^{-1}$ at each pair in
the regular identity. This uses no uniformity of $a$ across parameters.
