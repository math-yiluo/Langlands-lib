# Adelic conjugacy classes over one stable class meeting a compact set

`AdelicClassCompactFinitenessStatement` is the second of the two finiteness counts behind the finiteness of pairs in `RegularOrbitFinitenessStatement` (`Langlands/Stabilization/Elliptic/RegularOrbitFiniteness.lean`). It takes over the data of that statement:

* a number field $F$ and group schemes $J$ and $G$ over $\operatorname{Spec} F$, with $G$ affine and locally of finite type, and both connected reductive (`IsConnectedReductive`);
* an inner twisting `e : InnerIdentification J G`: a group isomorphism $\psi$ from the points of $J$ to the points of $G$ over $\bar F$-schemes, natural in the test scheme, such that for every $\sigma \in \operatorname{Gal}(\bar F/F)$ there is $u \in G(\bar F)$ with $\sigma(\psi(x)) = u\,\psi(\sigma(x))\,u^{-1}$ for all $x \in J(\bar F)$.

Fix `z : StrongClass F J`, a conjugacy class of $J(\bar F)$ containing a rational element whose centralizer is an elliptic maximal torus. Write $\gamma_0 \in J(F)$ for the representative `z.rep` chosen once and for all. `e.image z` is the conjugacy class of $\psi(\gamma_0)$ in $G(\bar F)$. `AdelicClasses F G (e.image z)` is the set of $G(\mathbb A_F)$-conjugacy classes whose image under $a \mapsto a \otimes 1$ is the conjugacy class in $G(\mathbb A_F \otimes_F \bar F)$ of the image of $\psi(\gamma_0)$ under $b \mapsto 1 \otimes b$. Equivalently, these are the conjugacy classes contained in `adelicLocus F G (e.image z)`.

The statement says: for every compact $C \subseteq G(\mathbb A_F)$, only finitely many `a : AdelicClasses F G (e.image z)` contain an element of $C$.

## Source

Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986) (`kottwitz-1986-elliptic-singular-terms`), Proposition 8.2, proof for a fixed semisimple $\gamma_0 \in G_0(F)$ (printed pp. 390–391). Fix $\gamma \in G(\mathbb A_F)$ whose class comes from $\gamma_0$ and a compact open subgroup $K$ of $G(\mathbb A_{F,f})$. Choose a finite set $V$ of places, containing the infinite ones, such that the following hold for $v \notin V$:

* (a) $G$ is unramified at $v$ and $K = K_v K^v$ with $K_v$ hyperspecial;
* (b) $\gamma_v \in K_v$, and $1-\alpha(\gamma_v)$ is $0$ or a unit for every root $\alpha$;
* (c) $C \subseteq \prod_{v \in V} G(F_v) \times \prod_{v \notin V} K_v$.

At every place the stable class of $\gamma_v$ contains only finitely many conjugacy classes. By Proposition 7.1 (printed p. 385), every class meeting $C$ and coming from $\gamma_0$ contains an element $\gamma'$ with $\gamma'_v = \gamma_v$ for all $v \notin V$. Hence there are only finitely many such classes.

The statement adapts this step. The base element is the image $\psi(\gamma_0)$ of a strongly regular elliptic element of the reference group $J$, which is any inner form of $G$, rather than a semisimple element of the quasi-split inner form. The classes counted are those in its geometric adelic class, `AdelicClasses F G (e.image z)`, instead of the classes that come from $\gamma_0$ in the sense of §8.1 (printed p. 390). For a class in `AdelicClasses F G (e.image z)` every local component is conjugate to $\psi(\gamma_0)$ over an algebraic closure of $F_v$. The centralizer of $\psi(\gamma_0)$ is a torus, hence connected, so these components are stably conjugate, as the argument requires.

This file states the assertion and does not prove it. Together with `StrongClassCompactFinitenessStatement` (`Langlands/Stabilization/Elliptic/StrongClassCompactFiniteness.lean`) it is an input for the finiteness of pairs in `RegularOrbitFinitenessStatement`.
