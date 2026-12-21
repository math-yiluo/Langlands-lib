# A mixed parameter for split SO₅

For the nonarchimedean parameter convention of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.5 pp. 19–20 and §1.10 pp. 29 and 32–33, consider the following example derived from the [standard planes](LocalPlane.md). The source is `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

`Index.mixedPlane W` is the class of

$$
(w,d,a)\longmapsto \begin{pmatrix}d&0\\0&a\end{pmatrix},
\qquad d,a\in\mathrm{SL}_2(\mathbb C).
$$

Here $d$ is the Deligne coordinate and $a$ the Arthur coordinate. The construction works for any group $W$ with a topology, in particular for the Weil group of a $p$-adic field. The block sum has determinant one. Its restriction to $W$ is constant at the identity, hence continuous, semisimple and bounded. The entries on the two special linear factors are coordinate polynomials or zero. The two-dimensional matrix $J$ with rows $(0,1)$ and $(-1,0)$ satisfies $g^t J g=J$ by the determinant formula. Consequently $J\oplus J$ gives an invertible skew Gram matrix for the sum. `Parameter.parityMatrix` converts these matrix identities to the required alternating pairing.

`mixedPlane_not_tempered` and `mixedPlane_not_coTempered` hold on the entire conjugacy class. If any representative kills a given group element, cancellation of the change of basis forces each block at that element to be the identity. The upper unipotent matrix with upper right entry one violates this conclusion on the Arthur factor. It also violates it on the Deligne factor, where every swap of a tempered representative acts trivially.

The [induction measure](StandardDegree.md) is the degree of the standard dual representation, here $N=4$. Both planes separately have degree two. This splitting does not assert a proper Levi presentation. Such a presentation would have to insert each GL block together with its dual, with residual degree $4-2\sum_i k_i<4$. Neither a packet nor any character comparison is assumed for the two exclusions.
