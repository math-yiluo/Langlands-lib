# Tensor labels for a Levi meeting both components

`InitialComponentPairedStatement` is a criterion for identifying the
Levi labels used in the index-two case of `InitialComponentRoute`.
Its motivation is the Aubert comparison in AGIKMS, Lemma 7.2.2 and §7.3
(arXiv:2410.13504v3, pp. 122–129).

Let $P$ be a table Levi, $L$ its full Levi group with identity subgroup
inherited from the ambient group, and $N$ the residual table group.
Assume that the ambient group is nonarchimedean and the full Levi is
locally compact. Take a topological group isomorphism
$e:L\simeq G\times N$ agreeing with the prescribed table coordinates
via $a:G\simeq\mathrm{GL}_m(E)$. Here $G$ is Hausdorff, locally compact,
nonarchimedean, totally disconnected and $\sigma$-compact.

Use index-two data on $L,N$ with locally compact nonarchimedean identity
subgroups. Their terminal families must match rational realizations over
the same nonarchimedean local field. Take extension systems $I,J$ on
these groups with finite ordered root enumerations and center rank data
$Z,W$. Assume the following conditions.

* The differences of total and fixed ranks for $Z,W$ are equal. The
  table duality $\delta$ on residual labels agrees with that of $J$.
* The coordinates and a residual root embedding satisfy
  `InitialComponentFaces.Shape`, including the matching outside elements,
  the root actions, the embedded parabolics and radicals, and compactness
  of the residual parabolic quotients.
* For each face outside the image, the radical contains a subgroup with
  image $U\times 1$ under $e$, where $a(U)$ is a conjugate of the
  unipotent radical of a proper block parabolic.

Then for every irreducible supercuspidal $Y$ of $\mathrm{GL}_m(E)$ and
residual label $\tau$, there is a label $\pi$ of $L$ whose model is
$Y\boxtimes\tau$ in table coordinates. The model of its assigned dual
under $I$ is $Y\boxtimes\delta(\tau)$ in the same coordinates. These
are the two isomorphisms in `InitialComponentRoute.Labels`.
