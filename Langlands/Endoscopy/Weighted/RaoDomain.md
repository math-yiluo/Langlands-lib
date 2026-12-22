# The rational orbit as an open density domain

In the local shift calculation of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, II.1.5, pp. 194–195, the
parametrization of the unipotent contribution uses an orbit density.
Arthur, *The local behaviour of weighted orbital integrals*, §5, p. 246,
describes a density on an open domain in a Lie algebra. This file states
a derived criterion for producing the open set and polynomial used by
[RaoData](RaoChart.md) and [the compact average](RaoRealization.md).
It contains no proof.

## The domain

Let $G$ be a smooth affine group over a characteristic-zero
nonarchimedean local field $F$, $\chi$ a rational cocharacter and $Q_0$
the rational points of its dynamic parabolic. In the rational Lie
algebra take $X$ with $(d\chi(1),X,Y)$ an $\mathfrak{sl}_2$-triple for
some $Y$, or take $X=d\chi(1)=0$. Assume a nondegenerate symmetric
bilinear form invariant under the Lie algebra and under $Q_0$.
Write $W_n$ for the sum of the adjoint weight spaces of weights at least
$n$. Let $i:F^\alpha\to\operatorname{Lie}(G)(F)$ be an injective linear
map with image $W_2$. Then `raoDomain` is the set
$$
 O=\{x:\exists q\in Q_0,\ i(x)=\operatorname{Ad}(q^{-1})X\}.
$$
`RaoDomainStatement` asserts that $O$ is open and $aO\subseteq O$ for
some $a$ of norm greater than one.

The [filtration calculation](RaoGrading.md) gives $X\in W_2$,
$[X,W_0]=W_2$ and the square dilates of $X$ in its orbit. The last
property supplies the dilation. By [the parabolic action](RaoParabolic.md),
$W_0$ is the image of the tangent map of the inclusion and $W_2$ is
stable. To see the openness criterion, choose a linear left inverse of
$i$ and apply it to the orbit map on the smooth parabolic. The differential
at the identity is surjective by the bracket image, using right
conjugation. Thus the image contains a neighborhood of the point over
$X$, and translations by the induced linear automorphisms give openness
everywhere. Equivalently one can use left conjugation, which gives the
opposite sign on the bracket and the same image.

## Transport to a twisted space

Take a topological group isomorphism $j:G(F)\to M$ with $M$ locally
compact, a twisted $M$-space with point $p$, and a map $\xi$ from the
coordinate space to the twisted space. Assume that whenever
$i(x)=\operatorname{Ad}(q^{-1})X$ with $q\in Q_0$, one has
$\xi(x)=j(q)^{-1}p\,j(q)$. In particular this condition has to hold
for every representative of a point in $O$.

The statement gives orbit membership of $\xi(x)$ on $O$, closedness of
$Q=j(Q_0)$, and a polynomial $P$ nonzero somewhere on $O$ satisfying
`RaoLinearAction` for $Q$ and $\xi$. When $\alpha$ is empty the density
`raoDensity` is identically one. The construction uses the
[invariant pairing criterion](RaoForms.md) with $U=W_{-1}$ and
$\mathfrak p=W_0$. Its character identity uses invariance of the modular
character under the isomorphism $Q_0\simeq Q$. The existence of the
cocharacter, invariant pairing and compatible map $\xi$ is outside the
statement.
