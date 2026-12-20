# The tautological tangent vector for a twisted group

In Ngô, Lemma 3.5.3, the implication from Lie lattice containment
to integrality uses $\gamma_0\in\operatorname{Lie}(I_{\gamma_0})$.
`LieChart.selfCentralizing_twist` supplies the corresponding property on
all test schemes for an étale twist of the pullback of an affine group
locally of finite type over a field. It applies to any chart representing
the relative Lie functor with its adjoint action.

For a group scheme $G$ over $S$, let $D(T)$ denote the relative
dual-number thickening of a test scheme $T$ and $p_T$ its projection.
`CommutesOnDouble G` says that for each map $x:D(T)\to G$ reducing to
the identity, $x p_{D(T)}$ and $x D(p_T)$ commute in $G(D(D(T)))$.
By `selfCentralizing_iff`, this is equivalent to the tangent element
fixing the pullback of its own Lie vector. Indeed, the chart carries
the action to conjugation and the pulled back vector to the second of
the two maps. Surjectivity on tangent elements gives the converse
passage from vectors to all such $x$.

`CommutesOnDouble.twist` checks the equation in each trivializing frame
using the group isomorphism there. The sieve of tests with a frame is
étale covering. Maps out of the double thickening form an étale sheaf
by subcanonicity and continuity of the thickening functor applied twice,
so equality descends. Finally `exists_selfCentralizing` gives a chart
with the desired property over the field. Pulling it back and applying
the commutation criterion before and after twisting proves the result.
