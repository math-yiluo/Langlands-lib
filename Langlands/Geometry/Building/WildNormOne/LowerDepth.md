# Exact minimal congruent depth downstairs

Let $F$ be a local field of characteristic two containing $\mathbf F_4$,
$t$ a uniformizer and $a$ its image in $K=F^{\rm nr}$. Assume the Galois
quartic $D/K$ is given by `IsQuartic K D a v`, so $v^4+v=1/a$. For its
norm-one torus $T$ and a point $x$ of coordinate $1+av$,
`LowerDepthStatement` asserts
$$
x\in T(K)^{\rm mc}_r\quad\Longleftrightarrow\quad r\le 1/4
\qquad (r\ge 0).
$$
Here the subgroup is `minimalCongruentPoints`, with the affine and torus
hypotheses explicit. This includes membership at the endpoint and exclusion
at $1/3$.

This sharpens the lower-group estimate in
`notes/errata/kaletha-prasad-2023-bruhat-tits-new-approach.md`. The
calculation in `LowerEndpoint` motivates membership at $1/4$ using induced
images. For $1/4<r<1$, the estimates formulated in `LowerImages` and
`LowerModel` put both generating subgroups inside $1+a\mathcal O_D$ in
field coordinates. Membership of $x$ there would make $v$ integral, whereas
$v^4+v=1/a$ is nonintegral. Monotonicity handles the remaining depths.
The two kinds of generators are those of Kaletha–Prasad, *Bruhat–Tits
Theory* (2023), Definition B.10.8(2), p. 690, with the correction of
1 November 2024, p. 50.
