# Changing the base point of the transfer cocycle

Arthur, *A stable trace formula II. Global descent formulas*, §5, pp. 61–65,
compares two base points using the same lifts $u(\sigma)$ of the inner twist.
In the simply connected groups the two conjugating elements are $h$ and
$h\psi(k)$, with $k$ denoting Arthur's $k_{\rm sc}$ here.

`BaseCochain` specifies a function $v$ into the geometric adelic points
of the torus $R$ whose image modulo diagonal points is a locally constant
cocycle. `muClass` takes its class in adelic cohomology. `Represents` means
that the image of $v(\sigma)$ under $j$ is $h u(\sigma)\sigma(h)^{-1}$,
where the middle factor is taken diagonally.

`BaseChange` records the compatibility needed to use the torus calculation
of `TransferBoundary`. It assumes the twisted Galois law for $\psi$, the
identification of $R$ with its image via conjugation by $h\psi(k)$ after
applying $\psi$ to the given embedding, and common lifts of
$k^{-1}\sigma(k)$ and the correction of `TorusLift`. The latter condition
concerns the cochains before passing to classes. The construction of the
base points, the torus and these identifications is outside this lemma.

By injectivity of the torus map in `TorusLift`, `embed_w` identifies the
image of $w(\sigma)$ with $k^{-1}\sigma(k)$. For the cochains $b,c$ of
the two conjugating elements, `compare` expands the images under $j$,
uses the twisted Galois law and cancels in the group to get $b=wc$ by
injectivity of $j$ on geometric adelic points. Passing through the quotient
and multiplying classes gives `BaseChange.quotient`,
$$\mu_b\mu_c^{-1}=\texttt{L.ν}.$$
The direction matters. Arthur's $w_c$ on p. 64 uses $k\sigma(k)^{-1}$
transported by $\operatorname{Int}(h)\psi$. The element used here is its
inverse since conjugating $k^{-1}\sigma(k)$ by $k$ gives
$\sigma(k)k^{-1}$. Thus `L.ν` in this identification corresponds to
$\nu_c^{-1}$ in that comparison.
