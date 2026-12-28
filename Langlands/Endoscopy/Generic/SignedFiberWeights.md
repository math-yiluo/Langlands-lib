# Weights from a signed transfer fiber

`SignedFiberWeightsStatement` uses a finite extension $E/F$ of a
characteristic-zero nonarchimedean local field and the signed twist
$\theta$ on $G=\mathrm{GL}_n(E)$ for an involution of $E/F$. Take
embeddings $\iota:H\to G$ and $i:T\to M_n(E)$ onto the fixed group and
the skew matrices, with the conjugation action, two-sided Haar measure
$\nu$ on $H$ and regular Haar measure $\mu$ on $G$. Let $e$ be an
exponential chart at zero, $\beta$ the nondegenerate signed trace pairing,
$d(x)$ the commutator operator and $\psi$ a unitary additive character.
Assume `TwistedFibers` for $P$ with nonzero factor $\delta$ on a set
containing the chart target. Take $u$ of integral one on $G$.

There is an open neighborhood $U$ of zero in the chart source with the
following property. Fix twisted transfer data $D$ normalized for $\mu$
and an index $\gamma$ for which all representatives $y$ have separable
twisted norm $y\theta(y)$ over $E$. Write $\dim_F T=d_0+r$. For
$t\in F^\times$ and $s\in\mathbb C^\times$, put $a=|t|_F$, the Haar
modulus. There is an orbital row $R$ indexed by the representative
indices whose twisted classes meet $\iota(e(U))$, each such index used
once. The term at $x_k$ corresponding to $y$ has $t^2 x_k\in U$,
$$
p_k^{-1}y\theta(p_k)=\iota(e(t^2 x_k)),\qquad
w_k=\frac{D.\mathrm{factor}(\gamma,y)}{\delta s a^{d_0}}.
$$
Its positive self-dual mass $m_k$ measures the original twisted
centralizer. For $K=\ker d(x_k)$ take the self-dual measure $db$ of the
restriction of $\beta$ with respect to $\psi$. For every compact open
$S$ in a sufficiently small neighborhood of zero in $K$,
$$
D.\mathrm{centralizerMeasure}(y)\{z:p_k^{-1}zp_k\in\iota(e(S))\}
 =m_k\,db(S).
$$

For a test $\varphi$ whose `regularDilation` of degree $d_0$ by $t$ is
supported in $U$, the full twisted transfer sum of the tensor lift of
this dilation with $u$ equals $s a^{-2r} R(\varphi)$. For any finite
family $A_j$ of rows at separable matrices with self-dual masses one,
`RowChecks` for $R-\sum_j c_j A_j$ is equivalent to the identities
$$
\sum_{k:\ z\in H x_k}\frac{w_k}{m_k}
 =\sum_j c_j\sum_{k:\ z\in H x_{jk}} w_{jk}\qquad(z\in T),
$$
where $x_{jk},w_{jk}$ are the points and weights of $A_j$.

This internal calculation combines the local measure comparison of
`FiberFrameStatement` with `SignedNormChecksStatement`. It leaves the
numerical identities between the transfer factors and volumes to be
established in each application.
