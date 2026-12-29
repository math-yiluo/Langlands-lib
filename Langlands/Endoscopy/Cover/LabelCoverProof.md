# Double covers of rational points and their torus restrictions

`labelCover` proves `LabelCoverStatement`. For a fixed rational Borel pair
and the given ordinary torus inputs, the proof constructs one presentation
and one splitting. Every pair $p=(z,c)$ with $p^2=1$ then gives a double
cover by evaluation on the same compact central kernel.

This is the degree-two case of T. Kaletha, *Covers of reductive groups and
functoriality*, arXiv:2209.14357v2, Constructions 2.3.1 and 2.3.3,
Lemma 2.3.2, Fact 2.3.5(1) and the trivial Weil cochain case of Construction
2.3.7 (pp. 21–23). Equation (3.1.3) and its application on pp. 46–47
motivate the degree. The proof works with representatives in `HyperCocycle`
and compares them when their images in `HyperClass` agree.
The source is `kaletha-covers-2209-14357-v2`, SHA-256
`0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`.

## One extension before evaluation

The rational Borel containing the chosen torus witnesses quasi-splitness.
`getPresentation` uses `torusConjugation` for the action on $G_{\rm sc}(F)$
and `rationalFactorization` for surjectivity on points. Then
`borelPresentation` gives a topologically exact presentation

$$
1\longrightarrow T_{\rm sc}(F)\xrightarrow{r}H
\longrightarrow G(F)\longrightarrow 1,
\qquad H=G_{\rm sc}(F)\rtimes T(F).
$$

The identification $e$ of $G_{\rm sc}(F)$ with the kernel of $H\to T(F)$
is a topological group isomorphism. `topologyOfPoints` supplies the
Hausdorff topological group structures on $T(F)$ and $G(F)$ and local
compactness of $T(F)$ from the topology on affine points.

In `LabelCover.fromPresentation`, `torusSplitting` uses naturality of the
ordinary correspondences along $T_{\rm sc}\to T$ and bounded cochain
lifting. Applied to the identity family of all hypercocycles, it gives a
splitting $\sigma$ into the torus extension $D$ with the prescribed
corrected cocycle evaluations. Its projection agrees with `P.torusMap`.
The theorem `presentation` gives the central topological extension $E$
by dividing $D\times_{T(F)} H$ by the image of
$u\mapsto (\sigma(u)^{-1},r(u))$, writing $D$ for its total group.
It also gives continuous lifts from the kernel of $H\to T(F)$ and from $D$.
Precompose these lifts with $e$ and `toFamily`, respectively, to obtain
$i$ from $G_{\rm sc}(F)$ and $j$ from the universal torus cover.

## Restriction and comparison

The map $j$ lies over the given inclusion of $T(F)$ by admissibility.
On kernels it induces `familyKernelMap`, the dual of the first projection
$p\mapsto z$. Indeed, evaluating `toFamily` on a kernel element $k$ and a
family pair $(b,p)$ yields $k$ applied to the negative differential of $b$.
The pullback equation for $(b,p)$ identifies that differential with $z$.
Thus evaluation at $p$ after the kernel map gives precisely $k(z)$.

`LabelCover.restriction` applies `finitePushout` to $E$ at the character
of $p$ with values in $\mu_2(\mathbb C)$. This gives topological exactness,
centrality and a covering projection. Composing $i$ with the pushout map
lifts the derived map continuously. Since the first projection is a
homomorphism, $z^2=1$. The kernel calculation and the exact torus row from
`dualPullbackExact` allow `coverSquare` to identify the finite torus
pushout at $z$ with the topological pullback of the group cover along
$T(F)\to G(F)$. The induced homomorphism is unique with the prescribed
kernel map and values on the universal torus cover.

Finally `LabelCover.assemble` uses `labelTransition` at degree two for
representatives in the same class. The resulting isomorphism fixes the
kernel, lies over the identity of $G(F)$ and intertwines both lifts.
For uniqueness, agreement after precomposing the simply connected lift
with $e$ implies agreement on all of $\ker(H\to T(F))$ by surjectivity
of $e$. The uniqueness assertion of `labelTransition` now applies.
