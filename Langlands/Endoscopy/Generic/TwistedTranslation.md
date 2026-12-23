# Right translation of tests in twisted coordinates

`TwistedTranslationStatement` is the phase argument of `Tempered.ConicTranslationStatement` with two charts and a prescribed test. Work over a nonarchimedean local field $F$ with unitary additive character $\psi$. Use a finite-dimensional $F$-space $Y$ with its module topology, Borel structure, additive Haar measure and symmetric nondegenerate form $\beta$. A group $G$ with a Hausdorff topology acts through continuous linear transformations preserving $\beta$ and a continuous map $\chi$ from $Y$ to a Hausdorff space. Assume `MixedTranslation F q e` and equivariance of $e$ for conjugation when both coordinates lie in its source. Take $p\in F^\times$ with $p^h\to0$ and $a_n\in F^\times$ tending to zero.

Let $C$ be compact and disjoint from $\chi^{-1}(\chi(0))$. Choose compact open additive subgroups $M,W\subseteq Y$ with $W$ in the source of $e$. Write $L$ for the annihilator of $M$ under $\psi\circ\beta$. For all sufficiently large $n$, take any $h\ge0$ and $x$ with $p^h(x+M)\subseteq C$. Suppose a Schwartz–Bruhat test $b$ on $G$ is supported in the target of $q$ and on its source satisfies
$$b(q(y))=1_L(a_n^{-1}y)\,\psi(\beta(a_n^{-1}y,x))\,d$$
for a complex scalar $d$. For every $g\in G$ there are $w\in W$ and $r\in\mathbb C$ with $r\ne1$ and
$$b(jg e(w)g^{-1})=r b(j)\quad(j\in G).$$

This follows from `Tempered.ConicSeparationStatement` and the uniform mixed estimate. Allowing a scalar in the formula permits the normalization of a twisted box pushforward. Only the translating chart needs conjugation equivariance.
