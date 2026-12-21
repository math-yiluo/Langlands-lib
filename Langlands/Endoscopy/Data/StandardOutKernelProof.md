# `Out(G') = Aut(G')/Ĝ'` for standard endoscopic data

`Langlands.Endoscopy.Data.standardOutKernel` proves
[`StandardOutKernelStatement`](Out.md): for standard endoscopic data $D$ of a matrix
L-group whose dual group $\hat G$ is a reductive model (`MatrixLGroup.IsReductiveModel`),
the kernel `D.outKernel` of $\mathrm{Aut}(G')\to\mathrm{Out}(G')$ equals $\hat G'$ = `D.dual`.
This is the case $\theta=1$, $\mathbf a=1$ of Kottwitz–Shelstad, *Foundations of twisted
endoscopy*, §2.1, pp. 18–19, where the kernel is $\hat G'\cdot(Z(\hat G)\cap\mathrm{Aut}(G'))$
and $Z(\hat G)\subseteq\hat G'$. The Lean proof does not go through the general kernel
formula. It proves directly that the centralizer of $\hat G'$ in $\hat G$ lies in $\hat G'$.

## The centralizer of `Ĝ'`

`StandardOutKernel.mem_dual_of_commute` states: if $g\in\hat G$ commutes with every element
of $\hat G'$, then $g\in\hat G'$. Here $\hat G'=Z_{\hat G}(s)^\circ$, the identity component
of the centralizer of the semisimple element $s=\tilde s$ of the datum
(`EndoscopicDatum.mem_dual_iff`). For standard data the twist is $1$, so $s\in\hat G$.

1. By `exists_elliptic_replacement` (module
   `Langlands.Endoscopy.Data.StandardOutKernel.EllipticReplacement`) there is
   $s'=Q\,\mathrm{diag}(\mu)\,Q^{-1}\in\hat G$ with all $|\mu_i|=1$ and with the same
   centralizer as $s$ in $\mathrm{GL}_n(\mathbb C)$. Hence
   $\{x\in\hat G : sx=xs\}=\{x\in\hat G : s'x=xs'\}$, and so
   $\hat G'=Z_{\hat G}(s')^\circ$.
2. By `exists_compact_subgroup_of_elliptic` (module
   `Langlands.Endoscopy.Data.StandardOutKernel.EllipticCompact`) $s'$ lies in a compact
   subgroup $H\le\hat G$.
3. `IsReductiveModel.mem_connectedCentralizer_of_compact` (module
   `Langlands.Endoscopy.Data.StandardOutKernel.CompactCentralizer`) says that for an
   element $s'$ of a compact subgroup of $\hat G$, every $g\in\hat G$ centralizing
   $Z_{\hat G}(s')^\circ$ lies in $Z_{\hat G}(s')^\circ$. Applied to $g$, this gives
   $g\in\hat G'$.

## The kernel

`EndoscopicDatum.dual_le_outKernel` gives $\hat G'\subseteq$ `D.outKernel`. Conversely, let
$x\in$ `D.outKernel`. Then $x\in\mathrm{Aut}(G')\subseteq\hat G$, and there is
$h\in\hat G'$ with $xyx^{-1}=hyh^{-1}$ for all $y\in\hat G'$. The element $h^{-1}x$ lies in
$\hat G$. It commutes with every $z\in\hat G'$, because
$$z\,h^{-1}x=h^{-1}(hzh^{-1})x=h^{-1}(xzx^{-1})x=h^{-1}x\,z.$$
By `mem_dual_of_commute`, $h^{-1}x\in\hat G'$, hence $x=h\cdot h^{-1}x\in\hat G'$.
