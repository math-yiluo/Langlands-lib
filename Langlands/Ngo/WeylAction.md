# Weyl action and pointed monodromy

Ngô Bảo Châu, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), §1.3.6, pp. 11–12, records the monodromy of a pointed twisted Weyl torsor in a semidirect product. In §1.4.4 and formula (1.4.5), pp. 13–14, the same group acts on the split torus used to obtain the regular semisimple centralizer by twisting. The definitions here give the underlying group actions on root data. In that application the outer group acts through the automorphisms preserving a base. The construction works for any group $D$ with a homomorphism $a:D\to\operatorname{Aut}(P)$ for a root datum $P$.

In `Langlands.Ngo`, `weylAction a` gives a left action of $D$ on $W=P.\mathrm{weylGroup}$ by group automorphisms. At $d$ it is [the Weyl isomorphism](ToralWeylEquiv.md) `toralWeylEquiv (a d)`. Its compatibility with products follows from `toralWeylEquiv_comp`. The formula `weylAction_val` identifies its value in $\operatorname{Aut}(P)$ with $a(d)w a(d)^{-1}$.

The homomorphism `weylLift a` from $W\rtimes D$ to $\operatorname{Aut}(P)$ has formula `weylLift_apply`
$$
   (w,d) \longmapsto w a(d).
$$
It is the homomorphism given by `SemidirectProduct.lift` for the inclusion of $W$ and the map $a$. The conjugation formula verifies the compatibility required by the lift. On characters this convention applies $a(d)$ first, then $w$. Constructing a monodromy homomorphism into this group and identifying the resulting twisted torus are separate geometric steps.
