# The pinning subgroup and the action on the new centre

Let $p:\mathcal H\to W$ be the Weil projection on the matrix endoscopic extension and put $K=\ker p$. Write $i$ for the dual inclusion and $s$ for the section of the target L-group in `ZPair.DualRealization`. The subgroup `ZPair.pinningSubgroup` consists of the elements $x\in\mathcal H$ satisfying

$$
xh=kx\quad\Longrightarrow\quad s(p(x))i(h)=i(k)s(p(x))\qquad(h,k\in K).
$$

For a product $xy$, the intermediate conjugate $yhy^{-1}$ lies in $K$, so the two conditions compose. For inverses, $x^{-1}h=kx^{-1}$ is equivalent to $xk=hx$. This gives a subgroup $P$ satisfying `PreservesPinning`. When the matrix of $s(p(x))$ is the identity, the section element commutes with the target kernel. The displayed formula and injectivity of $i$ then force $h=k$. Thus `pinningCommutes` gives commutation of the matrix of $x\in P$ with the entire old dual group.

## The quotient topology

Let $\sigma:W\to\Gamma$ be a continuous homomorphism to a discrete group such that $s(w)$ has identity matrix on $U=\ker\sigma$. For `pinningQuotient` assume the projection $P\to W$ is surjective and a `SplittingTorus` for $P,\sigma$ has image in the old dual group.

For $w\in U$, take a lift $(g,w)\in P$. By `SplittingTorus.matrix_mem`, $g$ belongs to the torus. Thus $(g,1)\in\mathcal H$, and multiplying the lift on the left by $(g,1)^{-1}$ shows $(1,w)\in\mathcal H$. Both $(1,w)$ and $s(w)$ commute with their respective kernels, so $(1,w)\in P$. The resulting section $f:U\to P$ is continuous in the product and subspace topologies and sends $1$ to $1$. Since $p\circ f$ is inclusion of an open subgroup, the image under $p$ of every identity neighbourhood in $P$ is a neighbourhood in $W$. Translation makes $p$ open everywhere. It is therefore a quotient map. This proof uses no local compactness of $W$.

## The centre action

Assume $\sigma$ is surjective. Put $A=\texttt{New}\ E\ z$ and let $\rho$ denote `newAction E z`. For the Weil projection $q$ to the Galois group, `RespectsGalois` identifies the action by conjugation on the new centre with

$$
a_w(x)=x\circ\rho(q(w)^{-1}),\qquad x\in\operatorname{Hom}(A,\mathbb C^\times).
$$

For $w\in U$, the section commutes with the new centre in the target kernel, and injectivity of `d.new` gives $a_w(x)=x$. If $\sigma(w)=\sigma(v)$, apply this identity to $wv^{-1}$ and $a_v(x)$ to get $a_w(x)=a_v(x)$. Thus `centreAction` may use any lift of each $\gamma\in\Gamma$. The action laws follow from those of $a$ and independence of lifts. The displayed formula realizes every group element by precomposition with an additive automorphism of $A$. `CentreLattice.continuous_pull` gives continuity for each fixed $\gamma$ in the topology of pointwise evaluation. Discreteness of $\Gamma$ gives joint continuity.

## Origin

Kottwitz and Shelstad, *Foundations of twisted endoscopy*, Astérisque 255 (1999), §2.2, Lemma 2.2.A, pp. 21–23, use the subgroup preserving the splitting and a finite quotient for the torus action. Here the given inclusion and target section specify the action on the kernel. The identity-matrix section is a consequence of the ordinary-case hypothesis that the enclosing torus lies in the old dual. The descent on the new centre uses the lattice description of its Galois action in `ZParameter`.

Source `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`.
