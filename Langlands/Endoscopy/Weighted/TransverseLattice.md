# The kernel index of a transverse coroot

This is the lattice calculation behind [Halleck-Dubé, arXiv:2611.26750v1](https://arxiv.org/abs/2611.26750v1), §17.5, Lemma 17.22, especially (17.5.3). We use a center presentation $P$ with relation subgroups $R_L$, base $R_0$, map $q$ and lattices $\Lambda_L=q(R_L)$. Its kernel on each $R_L$ is $R_0$.

For $x\in R_L$, `CenterPresentation.rootKernel` is the annihilator of $R_0+\mathbb Zx$. The membership lemma identifies this with the kernel of evaluation at $x$ in the base center. `rootIndex` is the index of the center at $L$ in this kernel. When $\mathbb Zq(x)$ has finite index in $\Lambda_L$, `rootIndex_eq` gives
\[
 N=[\ker(x|_{Z_0}):Z_L]=[\Lambda_L:\mathbb Zq(x)].
\]
Indeed $R_0+\mathbb Zx$ maps to $\mathbb Zq(x)$, and it contains the kernel on $R_L$. The resulting index in $R_L$ therefore agrees with the image index. The finite annihilator quotient theorem gives the dual index.

For commensurable lattices $A,B$ in a rational vector space, let $u\in A,v\in B$ be nonzero with cyclic subgroups of finite indices $N_1,N_2$. If $mu=nv$ for positive integers $m,n$, this common multiple generates a common sublattice of indices $mN_1,nN_2$. Here a nonzero vector has infinite additive order, so the cyclic index formula reduces to multiplication by the positive integer. `Transverse.relative_index` applies `relativeIndex_formula` with this common sublattice.

`CenterPresentation.RankOne` records these hypotheses for the images of two relations. For vectors $a,b$ in a real normed space with $ma=nb$, `RankOne.length_ratio` proves
\[
 \frac{\|a\|}{N_1}=\operatorname{relativeIndex}(B,A)\frac{\|b\|}{N_2},
 \qquad \operatorname{relativeIndex}(B,A)=\frac{nN_2}{mN_1}.
\]
The proof takes norms and clears denominators. In a paired interval the relative index in this order is `PairedInterval.index`. The calculation assumes the indicated finite indices and matching multiples. It does not compute any transverse orbital integral.
