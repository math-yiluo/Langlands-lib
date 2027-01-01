# Transport between real twisted Levi spaces

`LeviHeightTransportStatement` derives a change of coordinates used for the Weyl covariance of heights in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, IV.1.1, pp. 425–427. It compares arbitrary origins, before imposing the normalization in part (i) of the lemma on p. 425.

Let $A$ and $B$ be rational Levi spaces in the component of an automorphism $\theta$ of finite geometric outer order over $\mathbb R$. Write $i_A,i_B$ for the ordinary inclusions, $z_A,z_B$ for the origins, and $\alpha_A,\alpha_B$ for the restricted automorphisms. In left coordinates `leviPoint` sends $x$ to $i_A(x)z_A$. Suppose $g$ transports $A$ to $B$ on every test scheme. There are an isomorphism $e:M_A\to M_B$ inducing conjugation by $g$ and a real point $y$ of $M_B$ with
$$
 i_B(y)z_B=gz_A\theta(g)^{-1},\qquad
 e\alpha_A=\operatorname{Int}(y)\alpha_B e.
$$
For every $x$, the coordinate of the transported point in $B$ is exactly $e(x)y$.

Choose split centers $C,D$ of the respective restricted twists and a `ParameterMap` for the transporter coset of $g$. Its linear map $p$ satisfies `IsHeightMap` for $e$. For group heights $a,b$ characterized by invariant rational characters, this gives
$$
 b(e(x))=p(a(x)),\qquad b(e(x)y)=p(a(x))+b(y).
$$
For any ambient split center and projections $P,Q$ satisfying `IsHeightMap` for $i_A,i_B$, one has $Qp=P$. These formulas identify both the linear change of height and the translation that must be taken into account in choosing compatible space heights.
