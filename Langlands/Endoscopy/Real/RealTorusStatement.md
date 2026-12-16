# Torus coordinates in the stable real discrete case

`RealTorusStatement` is a derived normal form for the real even orthogonal parameters of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix E.1, pp. 195–196 (`agikms-2410-13504-v3-pdf`). It concerns the standard orthogonal representation of the real Weil group. The coordinates are chosen for the torus description in Kaletha–Mezo, §5.2, especially Lemma 5.2.2 and its proof on p. 34 (`kaletha-mezo-2605-06922-v1-pdf`). The statement does not assert an identification of the pinned lift of the Weyl element or a correspondence with a representation of the real group.

Let the dimension be $2(m+1)$. Assume the standard matrix parameter satisfies the real `IsL` test and has a decomposition into pairwise inequivalent irreducible orthogonal blocks with `HasRealLines`. Thus it has the trivial and sign lines and $m$ planes. The assertion is that there is a unique tuple
$$
k_1>\cdots>k_m>0
$$
for which an element of the complex **special** orthogonal group brings the parameter to the following form. Adjoin a last coordinate $k_{m+1}=0$. In each hyperbolic pair the images of $z\in\mathbb C^\times$ and $j$ act as
$$
(u,v)\mapsto ((z/\bar z)^{k_i}u,(z/\bar z)^{-k_i}v),\qquad
(u,v)\mapsto(v,u).
$$
`IsWeightBasis` expresses this for all Weil elements by `twoDimensionalAction`. The last pair uses $(u,v)=(a+b,a-b)$ in the binary summand $2(a^2-b^2)$. The two lines occur as the sum and difference directions of this pair, including when $m=0$. Uniqueness concerns the tuple alone. The anticipated positive indices come from `RealPlaneStatement.weights`, ordered to select a chamber.

## Results proved here

`torusPairs` implements the coordinate change with its inverse. The original bilinear form becomes a sum of cross pairings $uv'+vu'$. On each pair the two complex characters cancel in these products, and the swap interchanges the products. The two normal forms in `RealWeil.cases_complex_j` thus give invariance under the full Weil group. The reflection `epsilon` swaps just the last pair. Since that weight is zero, `IsWeightBasis.reflect` shows the reflection preserves the displayed Weil action.

`IsWeightBasis.specialize` starts with any linear weight basis. It pulls the sum of cross pairings back to the original space and applies `invariant_symmetric_congruence` to this invariant symmetric form and the original form. The resulting commuting automorphism corrects the basis to an isometry. If its determinant is $-1$, composition on the target with `epsilon` corrects it to $+1$ without changing any weight. `HasRealTorus.conjugate` composes one such conjugating element with the inverse of a second to prove special conjugacy when the coordinates agree.

`RealTorusStatement.of_stable` deduces the result conditionally from the stated normal form and the block existence, semisimplicity, centralizer and odd block criteria. It uses finiteness of the literal dual centralizer and stability of the special class. It converts these intrinsic hypotheses into a decomposition and `HasRealLines` using `OrthogonalBlockExistenceStatement.realWeil`, `orthogonalSection` and `RealOddBlocksStatement.stable`.
