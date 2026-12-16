# Pullback of an invariant morphism

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), p. 92, §5.2, uses the Weyl action on the cameral curve.
This construction gives the induced action directly from the invariant
toral morphism and the characteristic parameter.

Let $W$ be a group scheme over $S$ acting on $T/S$. For maps
$\pi:T\to C$ and $a:U\to C$ over $S$, suppose $\pi$ is invariant,
meaning $\pi(wt)=\pi(t)$ on points of all test schemes over $S$.
`Langlands.GroupScheme.SchemeAction.invariantPullback` constructs an
action of $W\times_S U$ on $T\times_C U$ over $U$. For the cameral
application, $S$ is the curve and $U$ is the curve times the parameter
scheme. The chosen pullback is the one in `Langlands.Ngo.Hitchin.cameralCover`.

The action morphism keeps the $U$ component fixed and acts on the $T$
component. Invariance makes this pair of maps land in the pullback.
`InvariantPullback.project_hom` verifies the resulting formula on all
test schemes by naturality of the group action and of the pullback
adjunction. On any fixed test scheme over $U$, projection to $T$ is
injective on these points. The identity and multiplication laws thus
follow from the original laws via the multiplicative equivalence
`baseChangePointsEquiv`. `invariantPullback_act` gives the projection
formula for the resulting scheme action. The construction needs no
finiteness or smoothness hypotheses.
