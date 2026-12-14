# Central averages of ordinary restricted tensors

Suppose $q$ identifies a restricted product $\prod'_i(G_i,K_i)$ with $H$ as a topological group. Write $e:H\simeq P\times M$ for a splitting with $P$ abelian. Define `linearTensor` by multiplying the local tests in the coordinates given by $q^{-1}$.

Under the measure and topological hypotheses of `exists_kpTrace_linear_tensor`, with compact open levels outside a finite set, there are local central Haar measures $m_i$ and a nonzero constant $c$ independent of the character and the tests. Let $\omega$ be a continuous character of the centre of $M$ and $\omega_i$ its local restrictions under $q$ and the second coordinate of $e$. For continuous compactly supported $f_i$ equal to the indicator of $K_i$ outside a finite set of indices, the linear tensor is continuous and compactly supported. The $\omega$-central average of its split average at the second component of $e(q(x))$ equals
$$c\prod_i\int_{Z(G_i)}f_i(zx_i)\omega_i(z)\,dm_i(z).$$

`linear_centre` applies `kpTrace_mem_center_iff` using injectivity of $q$ and the single-coordinate embeddings. Use $q^{-1}$ for the proper global projection and identity maps locally in `kpTraceProjectedProduct.global` and `exists_normalized_product`. The remaining indicator identity follows from `single_tail`. For $g\in K_i$, the product $zg$ belongs to the level exactly when $z$ does, and the central character is trivial on central elements of that level for almost all $i$.
