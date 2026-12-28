# Discriminant normalization of a signed transfer row

`SignedFiberComparisonStatement` uses the signed inverse transpose twist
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

Every neighborhood of zero in $T$ contains an open neighborhood $U$
inside the chart source with the following property. Fix transfer data
$D$ normalized for $\mu$ and an index $\gamma$ such that each
representative $y$ has separable $y\theta(y)$ over $E$. For each such $y$
whose twisted class meets $\iota(e(U))$, assume the tangent action at
$y$ has fixed space of dimension $r$. Write $\dim T=d_0+r$.
For $t\in F^\times$ write $q$ for its Haar modulus and take $c\ne0$
complex. Set $s=c\sqrt{\tau}/\sqrt{\delta}$.

There is an orbital row $R$ enumerating the representative indices whose
twisted classes meet $\iota(e(U))$, once each. For its point $x_k$ and
corresponding representative $y_k$, there is a $p_k$ with $t^2x_k\in U$
and $p_k^{-1}y_k\theta(p_k)=\iota(e(t^2x_k))$. Its weight is given by
$$
\Delta(y_k)=\sqrt{\delta}\,q^{d_0}\Delta_1(x_k)\ne0,\qquad
w_k=\frac{D.\mathrm{factor}(\gamma,y_k)}{\Delta(y_k)c\sqrt{\tau}}
       \Delta_1(x_k).
$$
The term has positive self-dual mass $m_k$. For every compact open
$S$ in a sufficiently small neighborhood of zero in $\ker d_{x_k}$,
the original twisted centralizer measure at $y_k$ assigns mass
$m_k\,db(S)$ to the elements $z$ with $p_k^{-1}zp_k\in\iota(e(S))$.
Here $db$ is the self-dual measure for the restriction of $\beta$ and
$\psi$.

For tests $\varphi$ whose degree $d_0$ regular dilation by $t$ is
supported in $U$, the full twisted transfer sum of its tensor lift with
$u$ equals $s q^{-2r}R(\varphi)$. For any finite family $B_j$ of rows
at separable matrices with self-dual masses one, `RowChecks` for
$R-\sum_j b_j B_j$ is equivalent to the following equality for every
$z\in T$, writing $x_{jk},w_{jk}$ for the points and weights of $B_j$.
$$
\sum_{k:z\in Hx_k}
\frac{D.\mathrm{factor}(\gamma,y_k)}{\Delta(y_k)c\sqrt{\tau}\,m_k}
=\sum_j b_j\sum_{k:z\in Hx_{jk}}\frac{w_{jk}}{\Delta_1(x_{jk})}.
$$
This combines `SignedFiberWeightsStatement` with
`SignedAdjointDiscriminantStatement` and invariance of the Lie factor.
The fixed-space dimension is an input. The comparison does not evaluate
the residual transfer factors or centralizer volumes.
