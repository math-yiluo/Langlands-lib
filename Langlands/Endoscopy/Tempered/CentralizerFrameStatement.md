# Regularity from a centralizer frame

`Langlands.Endoscopy.Tempered.CentralizerFrameStatement` gives two of the
linear conditions for `AdjointSlicesStatement`. This is a derived lemma
for the regular orbital comparison of [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189.

Over a complete nontrivially normed field $F$, let $Y,B$ be finite-dimensional
normed spaces, $R$ a finite-dimensional normed algebra, and $i:Y\to R$ an
injective continuous linear map. Suppose $t:R\to F$ is linear and cyclic,
so $t(uv)=t(vu)$, and the pairing $\beta(y,z)=t(i(y)i(z))$ has zero left
radical. Fix $x\in Y$ with $[i(x),i(Y)]\subseteq i(Y)$.

Let $C_w:B\to Y$ be continuous linear maps depending continuously in
operator norm at $x$. Suppose $C_x$ is injective and its image contains
every element commuting with $x$ in the algebra via $i$. For all $w$ near
$x$, suppose each $C_w(b)$ commutes with $w$. Let $q:Y\to B$ be continuous
linear with
$$
q(z)=0\quad\Longleftrightarrow\quad \forall b\in B,\ \beta(C_x(b),z)=0.
$$

Then $q$ is surjective. There exists a continuous linear endomorphism $d$
of $Y$ representing $[i(x),i(-)]$, and $\ker q=\operatorname{im}d$.
Moreover the image of $C_w$ is the full centralizer of $w$ in $Y$ for all
$w$ in a neighborhood of $x$. In applications $q$ is the differential of
the invariant map, but this criterion only uses the displayed kernel test.
