# Recovering the conjugated extension

`pairExtensionComparison` proves `PairExtensionComparisonStatement`, the
matrix comparison used in Kottwitz (1986), Lemma 9.7. Write $j$ for the dual
embedding, $D,E$ for the extensions, $x,y$ for the two conjugators, and
$u,v$ for their torus parameters. We view a matrix as an element over the
identity when conjugating an extension.

By `dualModelCentre`, $j(uv^{-1})$ is central, since $u$ and $v$ restrict to
the same point on the simply connected torus. Thus $r=y^{-1}x$ takes $s_D$
to $j(uv^{-1})s_E$ by conjugation. In `kernel_mem`, conjugation by $r$
maps the centralizer of $s_D$ into that of $s_E$, since the central factor
cancels from the commutation test. Continuity takes the identity component
into the identity component. The kernel condition on the two data gives
$r\widehat H_D r^{-1}\subseteq\widehat H_E$.

For each $\sigma$, choose $(g,\sigma)$ in the $x$-conjugate of $D$ and
$(h,\sigma)$ in the $y$-conjugate of $E$ inducing the given torus action.
Both belong to the ambient L-group, so $h^{-1}g$ belongs to its dual group.
It centralizes the image of $j$, hence belongs to that image by the
self-centralizer condition of `IsDualEmbedding`. The $y$-conjugate of $E$
contains this image. Consequently it contains $(g,\sigma)$ too.

For any $(d,\sigma)$ in the $x$-conjugate of $D$, $g^{-1}d$ belongs to its
kernel. The inclusion of kernels puts $g^{-1}d$ in the kernel of the
$y$-conjugate of $E$. Multiplication by the lift just obtained proves the
inclusion of extensions (`transfer_mem`). Applying the same argument with
the two sides exchanged proves equality, giving exactly the subgroup
condition of `ExtensionDatum.IsEquivalence` for $r$.
