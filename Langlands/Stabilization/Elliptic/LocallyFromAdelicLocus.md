# From local stable conjugacy at every place to the geometric adelic class

`LocallyFromAdelicLocusStatement` is the converse half of the class criterion in `RegularOrbitFinitenessStatement` (`Langlands/Stabilization/Elliptic/RegularOrbitFiniteness.lean`). It takes over the data of that statement:

* a number field $F$ and group schemes $J$ and $G$ over $\operatorname{Spec} F$, with $G$ affine and locally of finite type, and both connected reductive (`IsConnectedReductive`);
* an inner twisting `e : InnerIdentification J G`: a group isomorphism $\psi$ from the points of $J$ to the points of $G$ over $\bar F$-schemes, natural in the test scheme, such that for every $\sigma \in \operatorname{Gal}(\bar F/F)$ there is $u \in G(\bar F)$ with $\sigma(\psi(x)) = u\,\psi(\sigma(x))\,u^{-1}$ for all $x \in J(\bar F)$;
* `z : StrongClass F J`, a conjugacy class of $J(\bar F)$ containing a rational element whose centralizer is an elliptic maximal torus. Write $\gamma_0 \in J(F)$ for the representative `z.rep` chosen once and for all; `e.point z` is $\psi(\gamma_0) \in G(\bar F)$.

The two conditions on $x \in G(\mathbb A_F)$ are the following.

* `e.LocallyFrom z x`: for every place $v$ of $F$, every algebraically closed field $K$ with an $F$-algebra structure, and all $F$-algebra maps $j : F_v \to K$ and $i : \bar F \to K$, the image of the component $x_v$ under $j$ is conjugate in $G(K)$ to the image of $\psi(\gamma_0)$ under $i$.
* `x ∈ adelicLocus F G (e.image z)`: the image of $x$ under $a \mapsto a \otimes 1$ is conjugate in $G(\mathbb A_F \otimes_F \bar F)$ to the image of $\psi(\gamma_0)$ under $b \mapsto 1 \otimes b$.

The statement says: every $x \in G(\mathbb A_F)$ with `e.LocallyFrom z x` lies in `adelicLocus F G (e.image z)`.

The forward implication is elementary and is not part of this file. A conjugator over $\mathbb A_F \otimes_F \bar F$ maps to a conjugator over $K$ along the $F$-algebra map $\mathbb A_F \otimes_F \bar F \to K$, $a \otimes b \mapsto j(a_v)\,i(b)$.

## Source

Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986) (`kottwitz-1986-elliptic-singular-terms`), §8.1 (printed p. 390), says that the $G(\mathbb A_F)$-conjugacy class of $\gamma$ *comes from* $\gamma_0 \in G_0(F)$ when every local component of $\gamma$ maps to the stable class of $\gamma_0$ under the maps (8.1.1) induced by the inner twisting. `e.LocallyFrom z x` is the form of this condition used here, with the reference group $J$ an arbitrary inner form of $G$ and $\gamma_0$ strongly regular elliptic. The centralizer of $\psi(\gamma_0)$ is then a torus, hence connected, so stable conjugacy at $v$ is conjugacy over an algebraically closed field.

Kottwitz does not identify this condition with conjugacy over $\mathbb A_F \otimes_F \bar F$; the statement is derived. The standard argument runs as follows.

1. Take a finite Galois extension $E/F$ such that $\psi(\gamma_0) \in G(E)$ and its centralizer $T$ is defined over $E$ and split over $E$.
2. At each place $w$ of $E$ above $v$, the elements $g$ with $g\,\psi(\gamma_0)\,g^{-1} = x_v$ form a torsor under $T$, which has an $E_w$-point by Hilbert's Theorem 90 for the split torus $T$.
3. At almost every place an integral point exists. Kottwitz proves the analogous statement in the proof of Proposition 7.1 (printed pp. 385–386): a smooth transporter scheme over the valuation ring with a point over the residue field has an integral point.
4. The local conjugators therefore form a point of $G(\mathbb A_F \otimes_F E)$, which maps to $G(\mathbb A_F \otimes_F \bar F)$.

This file states the assertion and does not prove it.
