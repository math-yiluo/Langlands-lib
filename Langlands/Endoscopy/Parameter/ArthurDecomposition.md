# Decomposition of an A-parameter into blocks φ ⊠ S_b

This module states that every A-parameter of the Weil group of a $p$-adic field
decomposes into irreducible summands $\phi\boxtimes S_b$ with $\phi$ an irreducible
L-parameter whose restriction to the Weil group is bounded. The module states the
decomposition and does not prove it.

## The block

`temperedArthurBlock φ b` is the matrix of $\phi\boxtimes S_b$ in the coordinates
$\mathrm{Fin}\,e\times\mathrm{Fin}\,b$, where $e$ is the rank of $\phi$. At an argument
$t=((w,x),y)$, with $w$ in the Weil group, $x$ in the Deligne $\mathrm{SL}_2$ and $y$ in
the Arthur $\mathrm{SL}_2$, its entry at $((u,j),(u',j'))$ is

$$\phi(w,x)_{u,u'}\cdot S_b(y)_{j,j'},$$

the Kronecker product of $\phi(w,x)$ and $S_b(y)$. Here $S_b$ is
`GlobalGL.arthurEntry b`, the Library's model of the $b$-dimensional irreducible
algebraic representation of $\mathrm{SL}_2$. This is the entry formula of
`GlobalGL.TensorFormula` and of `arthurBlock` in `Langlands.Endoscopy.Parameter.TensorBlocks`,
with the whole L-parameter $\phi$ in place of a Weil representation tensored with
$S_a$.

## The statement

`ArthurDecompositionStatement`: let $\psi$ be an A-parameter of rank $N$ for the Weil
group of $E$ (`ARep nonarchimedean (weilSubgroup F E) N`). Then there are

- a number $r$ of blocks, ranks $e_i>0$ and L-parameters $\phi_i$ of rank $e_i$,
- dimensions $b_i\ge 1$ of the Arthur factors,
- a listing $\sigma$ of the coordinates $\Sigma_i\,\mathrm{Fin}\,e_i\times\mathrm{Fin}\,b_i$
  by $\mathrm{Fin}\,N$, and a matrix $g\in\mathrm{GL}_N(\mathbb C)$,

such that

1. each $\phi_i$ is tempered (`TemperedL`): the closure of the image of the Weil group
   under $\phi_i$ is compact;
2. each $\phi_i$ is irreducible: the only subspaces of $\mathbb C^{e_i}$ stable under
   all matrices $\phi_i(z)$ are $0$ and $\mathbb C^{e_i}$;
3. for every argument $t$, $g\,\psi(t)=M(t)\,g$, where $M(t)$ is the block-diagonal sum
   of the blocks `temperedArthurBlock (φ i) (b i) t`, reindexed by $\sigma$.

In other words $\psi\cong\bigoplus_{i=1}^r\phi_i\boxtimes S_{b_i}$. This module
expresses the direct sum by conjugacy to an explicit block-diagonal matrix,
using the same change of basis at every argument.

## Origin

AGIKMS write the good-parity part of an A-parameter as
$\bigoplus_{i=1}^t\phi_i\boxtimes S_{d_i}$, "where $\phi_i$ is an irreducible
representation of $L_E$ with $\phi_i(W_E)$ bounded, and $S_d$ is the unique
$d$-dimensional irreducible algebraic representation of $\mathrm{SL}_2(\mathbb C)$" (§1.5,
p. 20); §3.1 (p. 63) uses the same form for a single summand. The statement here is this
decomposition for an arbitrary A-parameter of $\mathrm{GL}_N$, without the parity
condition. It holds because the restriction of $\psi$ to the Arthur $\mathrm{SL}_2$ is
algebraic, hence a sum of isotypic components $\phi\boxtimes S_b$. On each multiplicity
space $\phi$ the commuting group $L_E$ acts with bounded image of $W_E$ and algebraically
on the Deligne $\mathrm{SL}_2$, so this representation is completely reducible.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`, §1.5 (p. 20) and
§3.1 (p. 63). The block-matrix formulation is internal to the Library.
