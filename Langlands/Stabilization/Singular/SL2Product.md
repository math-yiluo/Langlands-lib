# A noncentral product with a central coordinate

`SL2ProductStatement` is a direct example for the distinction between centralizers in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §3.1, pp. 377–378, and the omissions in §9.5, pp. 393–394. The example and the version over test rings are derived from the norm-one matrix embedding in `Langlands.Endoscopy.EllipticSL2.Matrix`.

Write $T_d(R)$ for the norm-one units of $R[\omega]/(\omega^2-d)$ and use the embedding
$$
a+b\omega\longmapsto \begin{pmatrix}a&b\\db&a\end{pmatrix}.
$$
Over any commutative ring $R$, if $b$ is a unit, the statement characterizes all points commuting with $(t,1)$ in $SL_2(R)^2$ as the unique images of points of $T_d(R)\times SL_2(R)$.

Over a characteristic-zero field with $d$ nonsquare and $b\ne 0$, the section of the product is given by `rationalSection` and the identity. Its entire centralizer functor is represented by the product of `schemeEmbed` with the identity of $SL_2$. This product group is not a torus. On rational points the pair is noncentral in the ambient group, whereas its matching pair is central in $T_d(F)\times SL_2(F)$. In particular a central second coordinate does not imply omission as a central element of the ambient group. The statement makes no assertion about transfer, relative regularity or orbital measures.
