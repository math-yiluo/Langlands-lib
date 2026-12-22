# Closed adelic conjugacy classes in the strongly regular elliptic locus

`RegularAdelicOrbitClosedStatement` says that the adelic conjugacy classes in the locus of a strongly regular elliptic stable class are closed. Its data are those of `RegularOrbitFinitenessStatement` in `Langlands/Stabilization/Elliptic/RegularOrbitFiniteness.lean`:

* a number field $F$ and group schemes $J$ and $G$ over $\operatorname{Spec} F$, with $G$ affine (`IsAffine G.X.left`) and locally of finite type, and both $J$ and $G$ connected reductive (`IsConnectedReductive`);
* an inner twisting `e : InnerIdentification J G`: a group isomorphism $\psi$ from the points of $J$ to the points of $G$ over $\bar F$-schemes, natural in the test scheme (`LocalGroupIso` over $\operatorname{Spec}\bar F$), such that for every $\sigma \in \operatorname{Gal}(\bar F/F)$ there is $u \in G(\bar F)$ with $\sigma(\psi(x)) = u\,\psi(\sigma(x))\,u^{-1}$ for all $x \in J(\bar F)$; so $\sigma(\psi)\psi^{-1}$ is inner;
* a strongly regular elliptic stable class `z : StrongClass F J`, a conjugacy class of $J(\bar F)$ containing a rational element whose centralizer is an elliptic maximal torus. Write $\gamma_0 \in J(F)$ for the representative `z.rep` chosen once and for all. `e.point z` is $\psi(\gamma_0) \in G(\bar F)$ and `e.image z` is its conjugacy class in $G(\bar F)$.

`adelicLocus F G (e.image z)` is the set of $y \in G(\mathbb A_F)$ whose image under $a \mapsto a \otimes 1$ is conjugate in $G(\mathbb A_F \otimes_F \bar F)$ to the image of $\psi(\gamma_0)$ under $b \mapsto 1 \otimes b$.

The statement says: for every $y$ in `adelicLocus F G (e.image z)`, the conjugacy class

$$\{x \in G(\mathbb A_F) : x = g y g^{-1} \text{ for some } g \in G(\mathbb A_F)\}$$

(`{x | IsConj y x}`) is closed in $G(\mathbb A_F)$, for the topology of `Langlands/Global/AdelicGroupPointTopology.lean`.

## Source

Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986) (`kottwitz-1986-elliptic-singular-terms`), does not state this closedness. The statement is derived from two facts.

* At every place $v$, conjugacy classes of semisimple elements of $G(F_v)$ are closed in $G(F_v)$. This standard fact is not proved in the source.
* Kottwitz's Proposition 7.1 (printed p. 385) is a local result for an unramified group over a $p$-adic field with hyperspecial maximal compact subgroup $K = G(\mathfrak o)$. Let $\gamma \in K$ be semisimple with $1-\alpha(\gamma)$ either $0$ or a unit for every root $\alpha$. Then every $\gamma' \in K$ that is stably conjugate to $\gamma$ is conjugate to $\gamma$ under $K$. Kottwitz applies it at the places outside a finite set in Corollary 7.3 (printed p. 387) and in the proof of Proposition 8.2 (printed pp. 390–391). There, conditions (a)–(c) on p. 390 arrange its hypotheses outside a finite set of places $V$, using that $1-\alpha(\gamma_0)$ is $0$ or a unit locally almost everywhere.

The derivation goes as follows. Let $x$ lie in the closure of the class of $y$; $y$ is semisimple, since it is geometrically conjugate to $\psi(\gamma_0)$, which lies in a torus. At each place, $x_v$ lies in the closure of the $G(F_v)$-class of $y_v$, which is closed, so $x_v = h_v y_v h_v^{-1}$ for some $h_v \in G(F_v)$. Outside a finite set of places, $x_v$ and $y_v$ lie in a hyperspecial $K_v$ and $y_v$ satisfies the root condition. Proposition 7.1 then allows $h_v \in K_v$, so the $h_v$ form a point $h \in G(\mathbb A_F)$ with $x = h y h^{-1}$.

This file states the assertion and does not prove it. Its conclusion is the closedness hypothesis of `Langlands.TraceFormula.isClosedEmbedding_twistedOrbitFunction_id` (`Langlands/TraceFormula/TwistedOrbitClosedEmbedding.lean`) for the identity endomorphism, which is how the closedness bears on the properness and integrability parts of `RegularOrbitFinitenessStatement`. That theorem makes the orbit map from the quotient by the centralizer a closed embedding.
