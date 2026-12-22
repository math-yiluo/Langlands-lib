# Strongly regular elliptic stable classes meeting a compact adelic set

`StrongClassCompactFinitenessStatement` is the first of the two finiteness counts behind the finiteness of pairs in `RegularOrbitFinitenessStatement` (`Langlands/Stabilization/Elliptic/RegularOrbitFiniteness.lean`). It takes over the data of that statement:

* a number field $F$ and group schemes $J$ and $G$ over $\operatorname{Spec} F$, with $G$ affine and locally of finite type, and both connected reductive (`IsConnectedReductive`);
* an inner twisting `e : InnerIdentification J G`: a group isomorphism $\psi$ from the points of $J$ to the points of $G$ over $\bar F$-schemes, natural in the test scheme, such that for every $\sigma \in \operatorname{Gal}(\bar F/F)$ there is $u \in G(\bar F)$ with $\sigma(\psi(x)) = u\,\psi(\sigma(x))\,u^{-1}$ for all $x \in J(\bar F)$.

A `z : StrongClass F J` is a conjugacy class of $J(\bar F)$ containing a rational element whose centralizer is an elliptic maximal torus. Write $\gamma_0 \in J(F)$ for the representative `z.rep` chosen once and for all. `e.image z` is the conjugacy class of $\psi(\gamma_0)$ in $G(\bar F)$. `adelicLocus F G (e.image z)` is the set of $x \in G(\mathbb A_F)$ whose image under $a \mapsto a \otimes 1$ is conjugate in $G(\mathbb A_F \otimes_F \bar F)$ to the image of $\psi(\gamma_0)$ under $b \mapsto 1 \otimes b$.

The statement says: for every compact $C \subseteq G(\mathbb A_F)$, the set of `z : StrongClass F J` for which $C$ meets `adelicLocus F G (e.image z)` is finite.

## Source

Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986) (`kottwitz-1986-elliptic-singular-terms`), Proposition 8.2 (printed p. 390), proof, first paragraph of the case where $G_{\mathrm{der}}$ is simply connected. Choose a faithful representation $G \to GL_n$ and map an element to the coefficients of its characteristic polynomial. Let $C'$ be the image of $C$ in $\mathbb A_F^n$; it is compact, and $C' \cap F^n$ is discrete and compact, hence finite. Every element whose class meets $C$ and comes from a semisimple element of the quasi-split inner form $G_0(F)$ has its coefficients in $C' \cap F^n$. Finally, only finitely many semisimple conjugacy classes of $G_0(\bar F)$ have a given image in $\bar F^n$.

The statement adapts this step. The reference group $J$ is any inner form of $G$, not only the quasi-split one, and the classes counted are the strongly regular elliptic classes `StrongClass F J`. The condition "comes from" of §8.1 (printed p. 390) is replaced by membership in `adelicLocus`. For $x$ in `adelicLocus F G (e.image z)` the characteristic polynomial of the image of $x$ equals that of $\psi(\gamma_0)$. Its coefficients therefore lie in both $\mathbb A_F^n \otimes 1$ and $1 \otimes \bar F^n$ inside $(\mathbb A_F \otimes_F \bar F)^n$, that is, in $F^n$. The argument does not use that $G_{\mathrm{der}}$ is simply connected. Since $\psi$ induces a bijection between the conjugacy classes of $J(\bar F)$ and those of $G(\bar F)$, distinct `z` have distinct images `e.image z`.

This file states the assertion and does not prove it. Together with `AdelicClassCompactFinitenessStatement` (`Langlands/Stabilization/Elliptic/AdelicClassCompactFiniteness.lean`) it is an input for the finiteness of pairs in `RegularOrbitFinitenessStatement`.
