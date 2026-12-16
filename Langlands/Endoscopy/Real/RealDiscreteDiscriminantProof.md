# The discriminant sign from real orthogonal blocks

`Langlands.Endoscopy.Real.realDiscreteDiscriminant` proves
[`RealDiscreteDiscriminantStatement`](RealDiscreteDiscriminantStatement.md).
Let $\phi$ be an orthogonal section for the real Weil group with twisting
character $\chi$. If its standard representation of dimension $2(m+1)$
is a direct sum of pairwise inequivalent irreducible orthogonal blocks,
then the standard lift $j$ satisfies
$$
\chi(j)=(-1)^{m+1}\quad\text{in }\mathbb Z^\times.
$$

This sign constraint is a deduction in the setting of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix E.1,
pp. 195–196 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The proof takes the block decomposition as given and requires no outer stability.

## Proof

By `Units.ext` and `Int.cast_injective` it suffices to compare the two
sides in $\mathbb C$. Write $f(i)$ for the determinant of $j$ on block $i$.
`OrthogonalBlocks.det_product` identifies the image of $\chi(j)$ with
$\prod_i f(i)$. On each plane, irreducibility and orthogonal parity give
$f(i)=-1$ by `det_j_plane`.

The two equivalences in [`realOddBlocks`](RealOddBlocksProof.md) determine
which indices contribute to the product.

* If some block has odd dimension, there are $m+2$ blocks. The trivial
  line $p$ and the sign line $q$ have $f(p)=1$ and $f(q)=-1$ by
  `IsRealLine.det_j`. All other blocks are planes. `Finset.mul_prod_erase`
  separates just $p$, leaving $q$ among the $(m+2)-1=m+1$ indices whose
  factors equal $-1$.
* If no block has odd dimension, all $m+1$ blocks are planes and the full
  product already has constant factor $-1$.

In either case `Finset.prod_congr` replaces the factors on the indicated
set by $-1$, and `Finset.prod_const` gives the required power.
