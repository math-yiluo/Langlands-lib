# Rational transport of the centralizer torus along an inner twisting

Write $\bar F$ for `AlgebraicClosure F` and $\Gamma = \operatorname{Gal}(\bar F/F)$. `InnerCentralizerTransportStatement` takes:

* a number field $F$ and connected reductive group schemes $J$ and $G$ over $\operatorname{Spec} F$ (`IsConnectedReductive`), and the hypothesis that $G$ has a `Choice` (a maximal torus over $F$ with the derived subgroup and a simply connected cover of it, `Langlands/GroupScheme/AlgebraicFundamentalGroup.lean`). For connected reductive $G$ this hypothesis always holds (`Langlands.GroupScheme.AlgebraicFundamentalGroup.nonempty_choice`);
* an inner identification `e : InnerIdentification J G` (`Langlands/Stabilization/Elliptic/RegularOrbitFiniteness.lean`): an isomorphism $\psi$ from the points of $J$ to the points of $G$ over $\bar F$-schemes, natural in the test scheme (equivalently, an isomorphism $J_{\bar F} \to G_{\bar F}$), such that for every $\sigma \in \Gamma$ there is $u \in G(\bar F)$ with $\sigma(\psi(x)) = u\,\psi(\sigma(x))\,u^{-1}$ for all $x \in J(\bar F)$;
* `y : StrongRepresentative F J` (`Langlands/Stabilization/Elliptic/RegularTransfer.lean`): a `Choice` of $J$ with maximal torus $i_y : T_y \to J$ over $F$, elliptic in the sense of `IsEllipticTorus`, and a rational point $t_y \in T_y(F)$ such that $i_y$ represents the centralizer of $\gamma_0 = i_y(t_y) \in J(F)$;
* a rational point $x \in G(F)$ (`SectionPoints F G`) whose image in $G(\bar F)$ is conjugate there to $\psi(\gamma_0)$ (`IsConj`, with both points taken in $\bar F$-points by `extendSection`).

The statement says: there is `r : StrongRepresentative F G` whose element is $x$, with maximal torus $i_r : T_r \to G$ and rational point $t_r$, together with an isomorphism $i : T_y \to T_r$ of commutative group schemes over $F$ and some $g \in G(\bar F)$, such that

* $i(t_y) = t_r$ (`rationalPoints.map`), and
* for every $t \in T_y(\bar F)$, $i_r(i(t)) = g\,\psi(i_y(t))\,g^{-1}$ in $G(\bar F)$ (`GroupScheme.affinePointsTarget` evaluates a morphism on $\bar F$-points).

The conclusion has exactly the form of the body of `RegularSetting.Transports` in `Langlands/Stabilization/Elliptic/RegularInnerForm.lean`, with $y$ in place of the chosen representative `z.rep` of a stable class and `e` in place of the inner identification of the `RegularSetting`.

## Source

Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986) (`kottwitz-1986-elliptic-singular-terms`), §9.6 (printed p. 394), after (9.6.1): for $\gamma$ in the $G(\bar F)$-conjugacy class of $\psi(\gamma_0)$, with connected centralizers $I$ of $\gamma$ and $I_0$ of $\gamma_0$, "$I_0$ is an inner twist of $I$". When $\gamma_0$ is strongly regular the centralizers are maximal tori. An inner twist between tori is an isomorphism over $F$, because inner automorphisms of a torus are trivial.

The argument, which the source leaves to the reader: choose $g \in G(\bar F)$ with $g\,\psi(\gamma_0)\,g^{-1} = x$ and put $\varphi = \operatorname{Int}(g) \circ \psi$.

* $\varphi$ maps the centralizer $T_{y,\bar F}$ of $\gamma_0$ isomorphically onto the centralizer of $x$ over $\bar F$. The centralizer of $x$ is a closed subgroup $T_r$ of $G$ over $F$, since $x$ is rational. It is a maximal torus over $F$, because it is one over $\bar F$, and $x \in T_r(F)$. Within a single group, where the point over $\bar F$ lies in a maximal torus of $G$ defined over $F$, the analogous step is `RationalCentralizerTorusStatement`, proved in the Library by `Langlands.Stabilization.Elliptic.rationalCentralizerTorus`.
* For $\sigma \in \Gamma$ the Galois conjugate of $\varphi$ is $\operatorname{Int}(h) \circ \varphi$ with $h = \sigma(g)\,u\,g^{-1}$. As $\gamma_0$ is rational, $\sigma(\psi(\gamma_0)) = u\,\psi(\gamma_0)\,u^{-1}$, so $h\,x\,h^{-1} = \sigma(g\,\psi(\gamma_0)\,g^{-1}) = x$. Hence $h \in T_r(\bar F)$ and $\operatorname{Int}(h)$ is trivial on $T_r$. So $\varphi$ restricted to $T_y$ descends to an isomorphism $i : T_y \to T_r$ over $F$, with $i(t_y) = t_r$ for the point $t_r \in T_r(F)$ with image $x$.
* $i$ carries $T_y \cap J_{\mathrm{der}}$ onto $T_r \cap G_{\mathrm{der}}$, because $\psi$ carries the derived group of $J_{\bar F}$ onto that of $G_{\bar F}$. The preimages of these tori in the simply connected covers are isogenous to them over $F$, and anisotropy is invariant under isogeny. So $T_r$ is elliptic (`IsEllipticTorus`) because $T_y$ is.
* The derived subgroup and its simply connected cover in the `Choice` of $G$ with torus $T_r$ are taken from the given `Choice` of $G$.

The Library statement `Langlands.Stabilization.Singular.CentralizerTwistStatement` (`Langlands/Stabilization/Singular/CentralizerTwist.lean`) asserts that $\operatorname{Int}(g) \circ \psi$ restricts to an inner identification of the full point centralizers, for rational points $y \in J(F)$ and $x \in G(F)$ whose centralizers are represented by given subgroups and any $g \in G(\bar F)$ with $g\,\psi(y)\,g^{-1} = x$. The present statement is the case of strongly regular elliptic points, where that inner identification descends to an isomorphism over $F$.

## Adaptation

The statement adapts the source rather than quoting it. It is restricted to strongly regular elliptic elements, bundled as `StrongRepresentative` with a `Choice` (maximal torus, derived subgroup and simply connected cover), and ellipticity is `IsEllipticTorus`, the anisotropy of the preimage of the torus in the simply connected cover. The inner twist of centralizers is stated as an isomorphism of the two tori over $F$ that takes one rational point to the other and agrees on $\bar F$-points with $\operatorname{Int}(g) \circ \psi$. The rational point $x$ of $G$ is given, and the statement produces a `StrongRepresentative` of $G$ with element $x$.

This file states the assertion and does not prove it.
