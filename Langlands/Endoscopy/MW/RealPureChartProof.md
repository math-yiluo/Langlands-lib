# A real pure inner form and its simply connected cover

`realPureChart` proves the [realization assertion](PureFrame.md) for a single simply connected cocycle. It supplies the group and cover identifications used in the construction on p. 17 of Mœglin and Waldspurger, vol. 1, I.1.11.

Write $S_A\to D_A\to G_A$ for the cover and derived inclusion of the given component and $q_A$ for their composite. Use the isomorphism of the algebraic closure of $\mathbb R$ with $\mathbb C$ to equip the former with finite Galois extension data. `GaloisCocycle.ofValues` turns the given crossed homomorphism $p$ into a scheme cocycle. Push it forward by $q_A$ and use `Cocycle.innerTwist` for affine descent. Its chart $e$ identifies the new group with $G_A$ over the algebraic closure. By naturality, evaluating the scheme cocycle on $a,\sigma\circ a$ amounts to pulling $p_\sigma$ back along $a$. Consequently the transition formula for the descended group gives
\[
 e_a(x)=\operatorname{Int}\big(q_A(a^*p_\sigma)\big)e_{\sigma\circ a}(x).
\]
Here $a$ is a test point of the field cover and $\sigma$ acts on that cover. `finiteGaloisFormConnectedReductive` gives connected reductivity, and `simplyConnectedDerivedCoverExistence` completes the new group to a component $B$.

To lift the chart, `lifts_iff` translates compatibility with $q_B,q_A$ on all test schemes to a commuting square of group schemes over the algebraic closure. Formation of the derived group and the simply connected cover commutes with this field extension. Functoriality gives the induced isomorphism on derived groups. By the universal property of the simply connected cover there is a unique lift over this derived isomorphism. Since the derived inclusion is monic, this is also the unique lift through the composites $q_B,q_A$.

Call the resulting local lift $s$. For each $\sigma$ the local map
\[
 x\longmapsto \operatorname{Int}(a^*p_\sigma)s_{\sigma\circ a}(x)
\]
also lifts $e$, by the displayed equation for $e$ and compatibility of $s$ with the projections. Uniqueness identifies it with $s_a$. This proves the required inner descent equation for the simply connected groups.
