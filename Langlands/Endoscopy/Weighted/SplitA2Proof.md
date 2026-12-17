# The two covolume ratios for split SL₃

`Langlands.Endoscopy.Weighted.SplitA2.computation` proves
[`ComputationStatement`](SplitA2.md) in the sum-zero plane of $\mathbb R^3$.
The center index is **one**. Of the two expressions in the statement, the one
with the torus covolume in the numerator gives this index.

## The proper diamond and its determinant

The simple coroots $a=(1,-1,0)$ and $b=(0,1,-1)$ have squared lengths $2$
and inner product $-1$. By `volT_eq` their Gram volume is $\sqrt{3}>0$,
so `gramVolume_pos_iff` gives linear independence. Thus both lines are nonzero
and $a$ lies outside $\mathbb R b$, giving trivial intersection. Their sum is
$L$ by definition. If either line contained $L$, it would contain the other
nonzero line, contradicting disjointness. This proves $\bot<A<L$ and $\bot<B<L$.

By `directionFlats_relative` the relative spaces are these very directions.
The disjointness and sum just proved give $d\ne0$ by
[`LeviSpaces.d_ne_zero_iff`](LeviSplitting.md). The proof transports the
singleton basis of $\mathbb R$ along $t\mapsto ta$ and $t\mapsto tb$.
Reindexing the concatenation by $\mathrm{Fin}(2)$ gives the ordered pair
$(a,b)$. Hence `LeviSpaces.d_mul_volumes` reads

$$
\sqrt{3}=d\,\sqrt{2}\,\sqrt{2},\qquad d=\frac{\sqrt{3}}2.
$$

The equality `center_eq` identifies $Z_A\cap Z_B$ with $Z_L$, so
$[Z_A\cap Z_B:Z_L]=1$. Dividing $d$ by this index gives $e=d$.

## Projected lattices

The singleton volumes above use the **directions**. For the covolumes $V_A,V_B$
we need the projections onto the **flats**. Take $(x,y)=(a,b)$ or $(b,a)$.
The vector $p=y+x/2$ is in the plane and satisfies
$\langle x,p\rangle=-1+2/2=0$. The residual $y-p=-x/2$ is perpendicular to
$(\mathbb R x)^\perp\cap L$. By `Submodule.eq_starProjection_of_mem_orthogonal`,
$p$ is the required projection. Its one-vector Gram determinant is

$$
\langle p,p\rangle=2+\tfrac12(-1)+\tfrac12(-1)+\tfrac14(2)=\tfrac32.
$$

Consequently $V_A=V_B=\sqrt{3/2}$. With $V_T=\sqrt3$, substitution gives

$$
d\frac{V_T}{V_A V_B}=\frac{3/2}{3/2}=1,\qquad
d\frac{V_A V_B}{V_T}=\frac{(\sqrt3/2)(3/2)}{\sqrt3}=\frac34.
$$

The second expression uses the order printed in [Halleck–Dubé, proof of
Lemma 17.18, (17.3.1), p. 180](https://arxiv.org/pdf/2611.26750v1#page=180),
with $M=T$, full Levi volume one and trivial torsion factors. The first agrees
with solving (17.3.3) and the following finite-index formula on p. 181 for the
index. The calculation concerns the explicit lattices and flats of this example.

The source is *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, `halleck-dube-2611-26750-v1`, PDF SHA-256
`c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`.
