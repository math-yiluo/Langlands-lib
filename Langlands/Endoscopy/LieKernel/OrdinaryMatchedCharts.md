# Matching the two pinned Galois actions

Let $T_H,T_S$ be the pinned tori over the algebraic closure and let $L$ be the transpose of the given cocharacter identification $\ell$. For an isomorphism $a:T_H\to T_S$ inducing $\ell$, `comp_eq_transpose` gives $a^*\chi=L\chi$. Consequently the differential satisfies
$$
(da\,v)(\chi)=v(L\chi).
$$
Under `CarriesRoots` each source root is the pullback of the corresponding target root. Thus regularity of $da\,v$ implies regularity of $v$.

`MatchedCharts` stores this isomorphism and charts for rational vectors $y,z$ with pinned coordinates $v,da\,v$. Write $f,e$ for the conjugating isomorphisms from the pinned tori to the two geometric centralizers. The induced geometric map of centralizers is $e\circ a\circ f^{-1}$. Starting from an `ImageAt` with rational map $b$, the lemma `of_image` uses the conjugators in the admissibility condition and sets $a=e^{-1}\circ b_K\circ f$. Its effect on cocharacters follows by cancelling $e$. Pulling back the first chart vector through $f$ gives $v$. The second chart has coordinate $da\,v$ by `RegularChart.geometricPoint_map`. This is the chart computation from `LieTrace.OrdinaryImageToral` with the two isomorphisms retained. Since the target chart gives regularity, the defining conditions for a row follow.

For any $\sigma$, let $u_0,w_0$ be the two Weyl corrections from `PinnedChart.weyl` on these charts. Pullback through $b_K$ commutes with Galois by `characterLattice.galoisRepresentation_precompose`. Testing this equality on characters pulled back along $e^{-1}$ and cancelling $f^{-1}$ gives
$$
L w_0\sigma_S=u_0\sigma_H L.
$$
For any $u\in W_H$, `exists_weyl_transpose` applied to $u u_0^{-1}$ gives $r\in W_S$ with $Lr=u u_0^{-1}L$. Hence $w=r w_0$ satisfies $Lw\sigma_S=u\sigma_H L$. This is `LiftsAction`, derived in `MatchedCharts.lifts` from a single rational image.

For any other source chart, use its own correction $u$ in that identity. Evaluating on the source vector gives $(da\,v)(w\sigma_S\chi)=\sigma((da\,v)(\chi))$. The lemma `stable_target` records this Galois stability of the target Weyl orbit.
