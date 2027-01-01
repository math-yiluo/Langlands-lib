# Comparing boundary Gram forms

This extension of `BoundaryGramGrowth` addresses a loss of diagonal information
in boundary pairing identities. Let $W,V,B$ denote synthesis for three finite
families $w,v,b$ of vectors. Write $D$ for multiplication of coefficients by
the rates $t_i$. `GramDomination w v t` means that for all $x$,

$$\|Wx\|\le\|Vx\|,\qquad
\operatorname{Re}\langle Wx,WD^2x\rangle\le
\operatorname{Re}\langle Vx,VD^2x\rangle.$$

`GramDomination.of_real` proves this for real rates if the Gram entries agree
off the diagonal and $\|w_i\|\le\|v_i\|$ for every index. In the weighted
pairing the diagonal differences are multiplied by $|x_i|^2t_i^2\ge 0$.

Assume `HasBoundaryGram w b t`, distinct rates bounded in modulus by $R>0$,
and nonzero boundary vectors. `HasBoundaryGram.exists_subspace_of_comparison`
allows either order of domination. For every real $\mu$ it supplies a
finite-dimensional subspace $Y$ in the space of the $v_i$ with
$|I|\le 2(\operatorname{rank} B+\dim Y)$. Each $y\in Y$ is $Vx$ for some
$x$ such that $Bx=0$ and

$$\operatorname{Re}\langle Vx,V((\mu-D^2)x)\rangle
\le (\mu+(1+R)^4)\|Vx\|^2.$$

Set $K=(1+R)^2$. The boundary identity yields
$-\operatorname{Re}\langle Wx,WD^2x\rangle=\|WDx\|^2$ on $\ker B$.
The determinant estimate on the range of $W$ can be pulled back along
any linear map of coefficients with loss of at most half the dimensions.
When $W$ is dominated by $V$, apply this estimate at $x$. It gives
$\|WDx\|\le K\|Wx\|\le K\|Vx\|$ on the resulting subspace, as needed.

When $V$ is dominated by $W$, apply the estimate at $Dx$ instead. On the
intersection with $\ker B$, comparison and Cauchy–Schwarz then yield

$$\|WDx\|^2\le -\operatorname{Re}\langle Vx,VD^2x\rangle
\le \|Vx\|\,\|WD^2x\|\le K\|Vx\|\,\|WDx\|.$$

This bounds $\|WDx\|$ by $K\|Vx\|$ and gives the asserted energy estimate.
The exact boundary identity and nonzero boundary values force all $t_i\ne 0$.
The map $W$ is injective by independence of the eigenvectors. Thus in both
cases $V$ is injective on the selected part of the boundary kernel. Rank-nullity
gives the dimension estimate after applying $V$.
