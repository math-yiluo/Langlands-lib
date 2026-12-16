# Sign labels for compact elliptic extension fibres

The model comes from Kaletha–Mezo, arXiv:2605.06922v1 (`kaletha-mezo-2605-06922-v1-pdf`), §5, Proposition 5.1.1 and Corollary 5.2.4, in the setting of AGIKMS, arXiv:2410.13504v3, Appendix E.1. The first result evaluates extensions on opposite components by a pairing. The second uses a torus character shifted by a half sum of roots and restores that half sum while leaving the action on components unchanged. This module treats the character calculation in split coordinates. It does not identify these coordinates with the normalized Tate–Nakayama pairing or select the labels of a given real form.

## Statement

Write $D=\{\pm1\}^{m+1}$, $A=\{\pm1\}$, $T=(S^1)^{m+1}$ and let $A$ act on $T$ by inversion of the last coordinate for the negative sign. Suppose $(p,q):C\to D\times A$ is a group isomorphism. For $z,d\in D$ put
$$
 B(z,d)=\prod_{i\,\colon z_i=-1}d_i,\qquad \eta_z=B(z,p(-))|_{\ker q}.
$$
This uses the unique nontrivial complex character in each sign coordinate. Write $\lambda=(k,0)$ for any $m$-tuple $k$ of natural numbers, $\rho=(m,m-1,\ldots,0)$ and $b=\lambda-\rho$ with natural number subtraction. Put $\xi_b(t)=\prod_i t_i^{b_i}$.

`RealEllipticLabelStatement` asserts that $z\mapsto\eta_z$ bijects $D$ with the complex characters of $\ker q$. For each $z,k$ there is a unique bijection $E$ from characters $r$ of $C$ extending $\eta_z$ to continuous characters of $T\rtimes A$ extending $\xi_b$ for which
$$
 r(s)\,E(r)(t,q(s)^{-1})=B(z,p(s))\,\xi_b(t)
$$
for every $r,s,t$ in these domains. The attached sign is its own inverse, so the order of inversion on that coordinate does not affect the formula.

## Results proved here

Symmetry follows coordinate by coordinate. A single negative sign in the second input detects the corresponding coordinate of the first, proving injectivity of `signLabel`. The equivalence `removeLabel` divides by the inflated character $B(z,p(-))$. The lemma `matchesLabel_iff` uses surjectivity of the torus norm and `ellipticCharacter_pullback` to reduce the displayed condition to `MatchesElliptic` for this new input. Thus the action of $q(s)$ on the extension is $r(s)/B(z,p(s))$. Twisting by a component character multiplies the matched extension by the same character. For strictly decreasing positive $k$, restoring the half sum replaces $b$ by $\lambda$ in the formula.

Given the statement and a `HasTorusCentralizer` comparison, `RealEllipticLabelStatement.of_centralizer` obtains $p$ from the inverse of that comparison. It gives the sign labels and matchings for the full orthogonal parameter centralizer with its original component map, recording the conjugation equation that specifies $p$.
