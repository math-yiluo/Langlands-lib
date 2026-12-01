# Cross cup products pulled back along two reduced morphisms with isomorphic pullbacks

Let \(P\) and \(P'\) be fibre products \(X\times_R Y\) and \(X'\times_R Y'\) of
smooth separated schemes over \(R\), with affine product covers \(W\) and
\(W'\) built from finite affine covers \(U,V\) and \(U',V'\) of the factors.
`crossCupH1` is the cross cup product \(x\otimes y\mapsto p_1^*x\cup p_2^*y\)
from \(H^1(X)\otimes H^1(Y)\) to \(H^2(P)\) on these covers. Let \(I\subset R\)
be an ideal with \(I^2=0\), and let \(r\) and \(r'\) be the closed immersions
of the reductions of \(P\) and \(P'\) modulo \(I\). Assume that \(P'\) is
quasi-compact.

Let \(n_1,n_2\) be morphisms from the reduction of \(P'\) to that of \(P\) over
\(R/I\). Let \(L\) be a line bundle on \(P\) with an isomorphism
\((r\circ n_1)^*L\cong(r\circ n_2)^*L\). Let \(f_X^{(k)}\colon H^1(X)\to
H^1(X')\) and \(f_Y^{(k)}\colon H^1(Y)\to H^1(Y')\) be linear maps such that,
for all compatible finite affine refinements of \(W\) and \(W'\), the
corrected pullback along \(n_k\) (`reducedSchemePullbackH1`) intertwines the
refined projection pullbacks (`refinedFirstPullback`,
`refinedSecondPullback`) with \(f_X^{(k)}\), respectively \(f_Y^{(k)}\).

`exists_refinementH2_crossCupH1_eq_of_pullbackIso` states the following. If
a tensor \(t\) has cross cup product refining to the first Chern class of
\(L\) (`RefinesToFirstChern`), then some finite affine refinement of \(W'\)
carries equal refined cross cup products of
\((f_X^{(1)}\otimes f_Y^{(1)})(t)\) and \((f_X^{(2)}\otimes f_Y^{(2)})(t)\).

## Proof

Choose a finite refinement \(V_1\) of \(W\) with a frame \(e\) of \(L\) on
which the refinement of \(\kappa(t)\) is \(c_1(L,e)\). Take a refinement
\(E_1\) of \(W'\) compatible with \(r\circ n_1\) and \(V_1\), and then a
refinement \(E_2\) of \(E_1\) compatible with \(r\circ n_2\) and \(V_1\)
(`nonempty_reducedChartRefinement`). The cover \(E_2\) refines \(W'\), and
both reduced morphisms have chart assignments from \(E_2\) into \(V_1\).

The degree-two quotient map `h2ToDegreeTwoQuotient` is injective, so it
suffices to compare the two refined cross cup products there. By
`crossCupH1_refinement_corrected`, each is the corrected degree-two pullback
along \(r\circ n_k\) of the refined class \(c_1(L,e)\). These two pullbacks
agree by `degreeTwoQuotientPullback_firstChern_eq_of_pullbackIso`.

## Morphisms interchanging the factors

`crossCupH1_refinement_corrected_swap`: let a system of local pullbacks of
corrected pullback type carry two refined projection pullbacks of the target
to the crossed ones of the source composed with maps \(g_X, g_Y\): the refined
first projection pullback of the target goes to the refined second projection
pullback of the source composed with \(g_X\), and the refined second to the
refined first composed with \(g_Y\). Then in degree-two cochains modulo
boundaries it sends the refined cross cup product of \(t\) to minus the refined
cross cup product of \(\mathrm{comm}((g_X\otimes g_Y)(t))\). The proof is that
of `crossCupH1_refinement_corrected`, with the graded commutativity of the cup
product in degrees one and one (`cupH1ToH2_swap`).

`exists_refinementH2_crossCupH1_eq_neg_comm_of_pullbackIso` is the variant of
the main theorem in which the second reduced morphism interchanges the factors
in this sense. Its conclusion is that the refined cross cup product of
\((f_X\otimes f_Y)(t)\) is minus that of
\(\mathrm{comm}((g_X\otimes g_Y)(t))\) on a common refinement.
