# A centralizer frame on an incident orbit

`Langlands.Endoscopy.Tempered.IncidentFrameStatement` concerns the
semisimple terms that contribute to the regular nilpotent comparison of
[AGIKMS v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4, pp. 188–189.
This derived criterion uses only the incidence condition, so it does not
require a separate test for semisimplicity.

Use the field, groups, embedding $i:Y\to R$, homomorphism $\rho$,
exponential chart $e$, coordinate space $B$ and additive Haar measure
$db$ of `StabilizerFrameStatement`. Assume $Y$ finite dimensional and
$i(g\cdot z)=\rho(g)i(z)\rho(g^{-1})$ for all $z$. Fix an `OrbitTerm`
$T$ with point $X$. Let $C_w:B\to Y$ be continuous linear maps depending
continuously on $w$ at $x$, with $C_x$ injective. Assume for all $w$
sufficiently close to $x$ that $C_w(B)$ consists precisely of the $z$
such that $i(z)$ commutes with $i(w)$.

Given a sequence $u_n\in F^\times$ and linear automorphisms $L_n$ of $B$,
assume for every $n$ and $g\in G$ that
$$
 g\cdot C_{u_n(g^{-1}\cdot X)}(b)=C_X(L_n b)\qquad(b\in B).
$$
Suppose $x$ lies in the closure of the points $u_n(g^{-1}\cdot X)$.
Then $C_X$ is injective and its image is the whole Lie centralizer of
$X$ in $Y$. For every linear $d:Y\to Y$ satisfying
$i(dz)=i(X)i(z)-i(z)i(X)$ one has
$$
 \dim_F(Y/\ker d)+\dim_F B=\dim_F Y.
$$
Also $T$ has a positive `FrameMass` $a$ in the coordinates $e\circ C_X$
relative to $db$, and a mass $a|\det A|_F$ after precomposing with any
linear automorphism $A$ of $B$. The absolute value is the additive Haar
modulus. The comparison of this mass with the weight of $T$ is separate.
