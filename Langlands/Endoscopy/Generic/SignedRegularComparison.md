# From a regular twisted norm to self-dual Lie orbits

`SignedRegularComparisonStatement` uses the signed inverse transpose twist
$\theta$ of $G=\mathrm{GL}_{n+1}(E)$ over a finite extension $E/F$ of a
characteristic-zero nonarchimedean local field. The two fields have
complete nontrivial ultrametric norms with $E$ a normed $F$-algebra.
Take embeddings $\iota:H\to G$ and $i:T\to M_{n+1}(E)$ onto the fixed
group and the skew matrices respectively, with conjugation as action.
Here $T$ is a finite-dimensional ultrametric normed $F$-space and $H$ is
locally compact, Hausdorff, totally disconnected and second countable.
Use a two-sided Haar measure $\nu$ on $H$ and a regular Haar measure
$\mu$ on $G$. Take an exponential chart $e$ at zero, a unitary additive
character $\psi$, the nondegenerate signed trace pairing $\beta$ on $T$,
and commutators $d_x$ in these coordinates.

Let $X,Y$ be the upper and lower moving summands. For $a$ the Haar
modulus of multiplication by $2$ on $F$, put
$$
\delta=a^{\dim(X\times Y)},\qquad \tau=a^{\dim Y-\dim X}.
$$
The difference is natural subtraction, with the inequality given by
`signedSplitting`. Assume `TwistedFibers` with factor $\delta$ for the
tensor map $P$ on a set containing the chart target, and let $u$ be a
test of integral one on $G$. Denote by $\Delta(y)$ the twisted
square-root discriminant for `signedTangentAction` at $y$ and by
$\Delta_1(x)=\sqrt{|\det' d_x|_F}$ the Lie factor. The prime denotes the
determinant on the quotient by the kernel and $|\cdot|_F$ is residue
normalized.

Take $z$ with $i(z)$ the opposite unit shift and put
$r=\dim_F\ker d_z$, $d_0=\dim_F(T/\ker d_z)$. In every neighborhood
of zero there is an open neighborhood $U$ of zero inside the chart source
with the following property. Take normalized twisted data $D$ at an
index $\gamma$, a scalar $t\in F^\times$, a constant $c\in\mathbf C^\times$
and $v$ with $t^2v$ in the chart source and $i(v)$ of separable
characteristic polynomial. Suppose every representative $y$ at $\gamma$
has $y\theta(y)$ of the same characteristic polynomial as
$\iota(e(t^2v))^2$.

Enumerate the representative indices whose twisted classes meet
$\iota(e(U))$, once each. For the corresponding $y_k$ there are $p_k$
and $x_k$ with
$$
 t^2x_k\in U,\qquad p_k^{-1}y_k\theta(p_k)=\iota(e(t^2x_k)),\qquad
 \operatorname{charpoly}(i(x_k))=\operatorname{charpoly}(i(v)).
$$
The twisted factor $\Delta(y_k)$ is nonzero. For $t^2a$ in the chart
source, $a\in Hx_k$ exactly when $\iota(e(t^2a))$ is twisted conjugate
to $y_k$. There are positive real $m_k$ measured on the original twisted
centralizer. For all compact opens $S$ in a sufficiently small neighborhood
of zero in $K_k=\ker d_{x_k}$ the volume of
$$
 \{u\in G_{y_k,\theta}:p_k^{-1}up_k\in\iota(e(S))\}
$$
for `D.centralizerMeasure` at $y_k$ is $m_k$ times the volume of $S$ for
the self-dual measure of $\psi$ and $\beta|_{K_k}$.

Let $B$ be any measured row, with one term per $H$-orbit of points whose
matrix is conjugate over $E$ to $i(v)$, and self-dual centralizer mass
one on every term. For $b_j$ its points set
$$
 w_j=\sum_{k:b_j\in Hx_k}
 \frac{D.\mathrm{factor}(\gamma,y_k)}{\Delta(y_k)c\sqrt{\tau}\,m_k}.
$$
Give the row weights $w_j\Delta_1(b_j)$, obtaining $B'$. With $q$ the
Haar modulus of $t$, the full twisted transfer sum on the tensor lift of
the regular dilation of $\varphi$ of dimension $d_0$ is
$$
 c\frac{\sqrt{\tau}}{\sqrt{\delta}}q^{-2r}B'(\varphi)
$$
whenever the dilated test is supported in $U$.

`SignedRegularRankStatement` supplies the fixed dimensions in
`SignedFiberComparisonStatement`. `SignedNormFiberStatement` places every
selected point in the same Lie fiber. Grouping the residual factors by
orbit gives the weights above, in the form used for
`SignedDiscriminantSlicesStatement`. The common characteristic polynomial
is a hypothesis and the transfer factors themselves remain explicit.
