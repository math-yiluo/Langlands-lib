# Comparison over the auxiliary torus

`Langlands.Endoscopy.Cover.AuxiliaryTorusStatement` gives the passage from
$S(F)$ to $S_1(F)$ in the proof of Kaletha, *Covers of reductive groups and
functoriality*, [arXiv:2209.14357v2](https://arxiv.org/abs/2209.14357v2),
§4.5, pp. 67–68, particularly the character product preceding (4.5.1).
It uses the torus functoriality of §2.2.

Write $S,S_1$ for the two groups of points. Take a continuous homomorphism
$d:S_1\to S$ and an equivariant map of cocharacter lattices, with ordinary
correspondences $L,J$ satisfying naturality for these maps. Write $f^*$ for
the induced map of dual tori. Assume bounded cochain lifting for both tori,
`TorusCoverAt` on the base, `TorusFunctorStatement`, `RelativeCharacterStatement`
and `WeilEvaluationStatement` at the indicated universes. First, if a parameter
cochain has value $a$ at the image of a pseudo-universal lift, the pulled
cochain has value $a$ at that lift with the pulled two-cocycle label.

Let $R,X$ be the root and endoscopic finite pushouts on $S$, with labels
$t_r,t_x$. For **every** parameter cochain $u_1$ on the larger dual torus of
label $f^*t_x$ there is a unique genuine continuous character $\mu$ with this
parameter on the actual pullback $X_1=X\times_S S_1$. Its parameter is tested
using the lift to $X_1$ obtained by pairing the map to $X$ with projection
to $S_1$.

For cochains $r,k$ on the original dual torus of labels $t_r,t_r/t_x$, the
formula
$$z=f^*(k)u_1/f^*(r)$$
gives an ordinary cocycle on the larger dual torus. For all $a\in R$, $b\in X$
above $d(s_1)$, every genuine character $\chi$ of parameter $r$ and relative
character $I$ of parameter $k$ satisfy
$$\chi(a)J(z)(s_1)=I(a,b)\mu(b,s_1).$$
On $\ker d$ the statement also gives $\mu(1,c)=J(z)(c)$. These are the toral
identities for $r=r_G/r_H$, $k$ from (4.5.1) and $u_1=r_1^{-1}$. No splitting
of $d$ is required. Identifying the geometric covers, these parameters and the
Kottwitz–Shelstad central character in an endoscopic datum is separate.
