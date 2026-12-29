# Covering orbit representatives for a rebased diagram

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, pp. 152–154, takes the covering Levi in the simply connected derived cover of the ambient connected centralizer. For (5)–(6) this module consistently uses the inverse transporter on the left as in the integral in (5).

Fix a `Family.Restriction` with smaller group $H$, vector $x$ and ordinary class labels $q$. For an embedding of $H$ as a split-torus Levi of the ambient group, `exists_refinement` constructs a `Refinement` by taking the covering Levi $P$ and a splitting of $x$. Write $f:P\to H$ for the projection, and $s(u)=df(u)+z$ for the translated differential. The input here is the Levi embedding. Neither a splitting nor any systems of covering representatives are required from the caller.

## The two actions

`vector q` is the inverse image of the ordinary point for $q$ under the stable-class bijection of `FrameCoverShift`. Equivariance and injectivity show that the lifted vectors represent precisely the $H(F)$-orbits (`ordinary`). For `stable_smul`, extend the rational action to geometric points downstairs and lift back by the same bijection. This proves that the covering stable class is invariant under the full ordinary action.

For each $q$, `Fibre q` indexes the orbits of $f(P(F))$ within its $H(F)$-orbit. For $c=(q,b)$, `transporter q b` is $a$ and `point c` is

$$\operatorname{Ad}(a^{-1}) X_{\rm SC}(q).$$

`shift_point` gives the same inverse action on the ordinary point, and `label` identifies its image in the rebased neutral Lie algebra up to rational conjugacy with the original matching label. The central term is retained in that image.

`refined` applies `simplyConnectedOrbits` directly on the covering Lie algebra using the identity projection. The ordinary scheme centre acts trivially by differential injectivity. The rational covering image has finite index after adjoining this centre by `LeviCoverIndexProof.finiteIndex`. The resulting index is finite, transporters are injective within a fibre, and the covering action agrees with the restriction of the ordinary action. Thus these points represent exactly the $P(F)$-orbits. Finally `classEquiv` identifies the indices with the rational class quotient based at the covering lift, and `classEquiv_iff` characterizes that equivalence by rational conjugacy.
