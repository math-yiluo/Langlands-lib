# Evaluation isomorphisms and realization of the action

Suppose $X$ represents the sheaf of families of a patch $B=(P,Q,e)$.
`Leg` records the properties common to the two evaluation maps. For one piece
$Y$ with torsor $R$, it projects each family to its values on $Y$, commutes
with restriction and translation, and gives a bijection onto the points over
each fixed lift $T\to Y$. The constructions `legP` and `legQ` use the evaluation
lemmas from `TorsorExcisionFamily`.

`Leg.ev` evaluates the family corresponding to $t:T\to X$ at a lift $a:T\to Y$.
Its value at the projections of $X\times_S Y$ defines `Leg.map` over $Y$.
Naturality gives `map_eval` for arbitrary tests over $S$ and `map_points` for
tests over $Y$, using the adjunction for pullback. The evaluation bijections
therefore give bijections on all hom sets into the two schemes over $Y$.
`isIso_of_yoneda_map_bijective` proves that `Leg.map` is an isomorphism.

`Leg.transfer` transports properties of the torsor projection along this
isomorphism. `descend` applies locality on the target for the fppf precoverage
to the two-member cover by the open and étale pieces. In particular it recovers
flatness, local finite presentation and surjectivity of $X\to S$.

With these properties, `realized` is the torsor obtained from the simply
transitive action and the representation. The action on the representing
scheme is compatible with the action on families by `Action.realize_smul`,
so evaluation preserves translations. `Leg.arrow` uses the action formula
for points of the pulled-back torsor to deduce equivariance of `Leg.map`.
