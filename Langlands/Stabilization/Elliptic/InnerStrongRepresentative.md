# Strongly regular elliptic rational classes of an inner form come from the quasi-split form

Write $\bar F$ for `AlgebraicClosure F` and $\Gamma = \operatorname{Gal}(\bar F/F)$. `InnerStrongRepresentativeExistenceStatement` takes:

* a number field $F$ and group schemes $J$ and $G$ over $\operatorname{Spec} F$;
* an inner identification `e : InnerIdentification J G` (`Langlands/Stabilization/Elliptic/RegularOrbitFiniteness.lean`): an isomorphism $\psi$ from the points of $J$ to the points of $G$ over $\bar F$-schemes, natural in the test scheme (equivalently, an isomorphism $J_{\bar F} \to G_{\bar F}$), such that for every $\sigma \in \Gamma$ there is $u \in G(\bar F)$ with $\sigma(\psi(x)) = u\,\psi(\sigma(x))\,u^{-1}$ for all $x \in J(\bar F)$;
* the hypotheses that $J$ is quasi-split (`IsQuasiSplit J`), that $G$ is connected reductive (`IsConnectedReductive G`), and that for every `Choice` $b$ of $J$ the group `b.derived` is simply connected (`IsSimplyConnected`). The group `b.derived` is the derived subgroup of $J$ (the field `isCover` of a `Choice` contains `IsDerivedSubgroup`), and a quasi-split group has at least one `Choice` (`Langlands.GroupScheme.AlgebraicFundamentalGroup.nonempty_choice`), so this hypothesis says that the derived group of $J$ is simply connected.

A `Choice F G` (`Langlands/GroupScheme/AlgebraicFundamentalGroup.lean`) is a maximal torus $T \to G$ over $F$ together with the derived subgroup $D \to G$ and a simply connected cover $C \to D$. A `StrongRepresentative F G` (`Langlands/Stabilization/Elliptic/RegularTransfer.lean`) is a `Choice` $a$ of $G$ with torus $T$ and a rational point $t \in T(F)$ such that

* `elliptic` (`IsEllipticTorus a`): every $\Gamma$-invariant $\mathbb Z$-linear form on the cocharacter lattice of the preimage $T_1$ of $T$ in $C$ vanishes; that is, $X^*(T_1)^\Gamma = 0$, so $T_1$ is anisotropic over $F$ (equivalently, $T$ is anisotropic modulo the centre of $G$);
* `centralizer`: the inclusion $T \to G$ represents the centralizer of the image of $t$ in $G$, as a subgroup functor on all $F$-schemes; that is, the scheme-theoretic centralizer of this element is exactly $T$.

Its `element` is the image of $t$ in $G(F)$, a strongly regular elliptic semisimple element.

The statement says: for every `r : StrongRepresentative F G` there is `y : StrongRepresentative F J` such that $\psi$ of the element of $y$ is conjugate in $G(\bar F)$ to the element of $r$. Both rational points are taken in $\bar F$-points by `extendSection`, and conjugacy is `IsConj` in the group $G(\bar F)$.

## Source

Kottwitz, *Rational conjugacy classes in reductive groups*, Duke Math. J. 49 (1982) (`kottwitz-1982-rational-conjugacy-classes`), §4 (printed p. 790), defines: a connected reductive group over a perfect field $F$ is *c-complete* if every semisimple conjugacy class defined over $F$ contains an element of $G(F)$, and the conjugacy class of $x$ is defined over $F$ if and only if $\sigma(x)$ is conjugate to $x$ for all $\sigma \in \Gamma$. Theorem 4.1 (printed p. 791): a quasi-split group whose derived group is simply connected is c-complete.

The deduction for strongly regular elliptic elements, which is not stated in the source in this form: let $\gamma$ be the element of $r$ and $x = \psi^{-1}(\gamma) \in J(\bar F)$. For $\sigma \in \Gamma$ and $u$ as above, $\gamma = \sigma(\gamma) = u\,\psi(\sigma(x))\,u^{-1}$, so $\sigma(x) = \psi^{-1}(u)^{-1}\,x\,\psi^{-1}(u)$. Thus the conjugacy class of the semisimple element $x$ is defined over $F$, and by Theorem 4.1 it contains some $y_0 \in J(F)$.

* Choose $g \in G(\bar F)$ with $g\,\psi(y_0)\,g^{-1} = \gamma$ and put $\varphi = \operatorname{Int}(g) \circ \psi : J_{\bar F} \to G_{\bar F}$. It carries the centralizer of $y_0$ onto the centralizer $T_{\bar F}$ of $\gamma$. So the centralizer $T_0$ of $y_0$, a closed subgroup of $J$ over $F$, is a maximal torus of $J$ over $F$.
* $\varphi$ restricted to $T_0$ is defined over $F$. Its Galois conjugate by $\sigma$ is $\operatorname{Int}(h) \circ \varphi$ with $h = \sigma(g)\,u\,g^{-1}$, and $h\,\gamma\,h^{-1} = \sigma(g\,\psi(y_0)\,g^{-1}) = \gamma$. Hence $h \in T(\bar F)$, and $\operatorname{Int}(h)$ is trivial on $T$.
* The resulting isomorphism $T_0 \to T$ over $F$ carries $T_0 \cap J_{\mathrm{der}}$ onto $T \cap G_{\mathrm{der}}$, because $\psi$ carries the derived group of $J_{\bar F}$ onto that of $G_{\bar F}$. The preimages of these tori in the simply connected covers are isogenous to them over $F$, and anisotropy is invariant under isogeny, so ellipticity of $T$ gives ellipticity of $T_0$.
* The derived subgroup and its simply connected cover in the `Choice` for $y$ can be taken from any `Choice` of $J$, with torus $T_0$; the rational point of $T_0$ is $y_0$.

Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986) (`kottwitz-1986-elliptic-singular-terms`), §9.6 (printed p. 394), uses this in (9.6.1). There, under the assumption of §9.3 that $G_{\mathrm{der}}$ is simply connected, the rational elliptic sum is written as a sum over representatives $\gamma_0$ of the stable classes in $G_0(F)$, with an inner sum over the $G(F)$-classes in the $G(\bar F)$-class of $\psi(\gamma_0)$. For strongly regular elliptic elements, this statement is the fact that every term of the sum is reached.

The clause `∀ r : StrongRepresentative F G, ∃ z, S.e.image z = r.stable` of `RegularInnerFormStatement` (`Langlands/Stabilization/Elliptic/RegularInnerForm.lean`) expresses the same fact for a `RegularSetting`.

## Adaptation

The statement adapts the sources rather than quoting them. Kottwitz's Theorem 4.1 concerns all semisimple conjugacy classes. Here only strongly regular elliptic elements are considered, bundled as `StrongRepresentative` with a `Choice` (maximal torus, derived subgroup and simply connected cover), and with ellipticity in the form `IsEllipticTorus` (anisotropy of the preimage torus in the simply connected cover) instead of "contained in an elliptic maximal torus". The hypothesis on derived groups is stated for every `Choice` of $J$. The conclusion is an existence of a representative of $J$ up to conjugacy over $\bar F$, as needed for the stable classes in (9.6.1).

This file states the assertion and does not prove it.
