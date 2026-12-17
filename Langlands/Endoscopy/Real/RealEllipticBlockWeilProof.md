# The embedding of two odd orthogonal blocks over the real Weil group

`Langlands.Endoscopy.Real.realEllipticBlockWeil` proves
[`RealEllipticBlockWeilStatement`](RealEllipticBlockWeilStatement.md).
The motivation is the factorization through an embedding in
[Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1, p. 196, (ECR), item (3)](https://arxiv.org/abs/2410.13504v3)
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The proof constructs an embedding of abstract groups in the coordinates of the
statement. Identifying it with a normalized endoscopic embedding and proving
the character identity are separate questions.

## The orthogonal action

Fix the signs $r$ and write $s=r(\mathrm{none})$. Let $I_+$ and $I_-$ be
the ordinary indices of positive and negative sign. On the block indexed by
$(I,t)=(I_+,s)$ or $(I_-,-s)$, put $\delta=(-1)^{|I|}t$. For $g$ in the
special orthogonal group of this block and $w\in W_{\mathbb R}$, `corrected`
acts by
$$
 C(g,w)x=\ell_\delta(w)g x,
$$
where $\ell_\delta$ is trivial on $\mathbb C^\times$ and takes $j$ to $\delta$.
The scalar commutes with every complex linear map, so `corrected_mul` gives
multiplicativity. In `corrected_form` the two scalar factors in the symmetric
bilinear form multiply to one. Since $\det g=1$, `corrected_det` gives
$$
 \det C(g,w)=\ell_\delta(w)^{2|I|+1}=\ell_\delta(w).
$$
This also covers a block with no ordinary pairs.

`pairing_coords` first writes the even pairing as a sum over hyperbolic pairs.
In `torusPairs` the last two coordinates $a,b$ become $(a+b,a-b)$, whose
cross pairing with $(a'+b',a'-b')$ is $2(aa'-bb')$. Then
`EllipticInvolution.split_cross` splits the form into the two odd forms with
last coefficients $2s$ and $-2s$. Transporting the product of the two corrected
operators back along `coords r` thus gives a full orthogonal representation
`realization` of $\Gamma=(\mathrm{SO}_+\times\mathrm{SO}_-)\times W_{\mathbb R}$.

## Determinant, lift and kernel

Conjugation preserves the determinant and `LinearMap.det_prodMap` multiplies
the two block determinants. On $\mathbb C^\times$ the product character and
$\chi$ are trivial. For $\chi$ this follows from `CompactBinary.complex_sign`,
since each nonzero complex number is a square. At $j$ the two orientations
multiply to $(-1)^{m+1}$ by `product_orientation`, which equals $\chi(j)$ by
hypothesis. The two Weil cosets exhaust the group. Hence `det_realization`
gives determinant $\chi\circ p$ for the projection $p\colon\Gamma\to W_{\mathbb R}$.

Apply [`orthogonalSection`](OrthogonalSectionProof.md) to $\Gamma$ with
character $\chi\circ p$. It gives a section whose standard action is
`realization`. The action on the even dual group factors through $p$, so
`SemidirectProduct.map` keeps the dual coordinate and projects the other
coordinate by $p$. The resulting homomorphism $\eta$ has Weil coordinate $w$
and its standard action in `coords r` is exactly the pair of operators $C$.

If $((g_+,g_-),w)$ lies in the kernel of $\eta$, its Weil coordinate gives
$w=1$. Both scalar factors equal one and the standard action is the identity.
In `injective_lift`, applying this identity to $(x,0)$ and $(0,y)$ in block
coordinates shows that $g_+$ fixes every $x$ and $g_-$ fixes every $y$.
Thus the kernel is trivial.
