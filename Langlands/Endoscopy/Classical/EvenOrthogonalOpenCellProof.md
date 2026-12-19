# Proof of the open-cell hypotheses for p-adic quasi-split SO(2m+2)

This module proves the five propositions of
[`EvenOrthogonalOpenCellStatement`](EvenOrthogonalOpenCellStatement.md):
`closedStatement`, `openCellStatement`, `integralModelStatement`,
`whittakerKernelStatement` and `projectionStatement`, and their conjunction
`OpenCellHypothesesStatement` as `openCellHypothesesStatement`, by pairing the
five theorems. Throughout, $F$ is a
p-adic field with its canonical topology, $G$ is
`EvenOrthogonal.MatrixModel.points m d` inside $H=\mathrm{GL}_{2m+2}(F)$, and
`s` is a standard flag. Let $B=$ `basis s`, $T=$ `turn s` and $L=$
`longMatrix F (cells s)`. The block shape $\mathcal S$ is
`shape (SplitBC.cutLabel .sp (cells s))`, with block upper triangular, block
diagonal, block unipotent upper and block unipotent lower subgroups
$P_{\mathcal S}$, $M_{\mathcal S}$, $N_{\mathcal S}$, $\bar N_{\mathcal S}$ of
$H$ (`BlockShape.parabolic`, `leviSubgroup`, `unipotentSubgroup`,
`oppositeUnipotentSubgroup`). Then $P=G\cap BP_{\mathcal S}B^{-1}$,
$M=G\cap BM_{\mathcal S}B^{-1}$, $N=G\cap BN_{\mathcal S}B^{-1}$, the opposite
radical is $\bar N=G\cap B\bar N_{\mathcal S}B^{-1}$, and the integration domain
is $N'=G\cap (BT)N_{\mathcal S}(BT)^{-1}$.

The source of the statements is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §1.2, §§1.7–1.8, Appendix D.2 and A.3; see the statement
page. The proofs below are the standard arguments for the big cell and for
lattice stabilizers, carried out in the coordinates $B$ in which the flag is
standard and conjugated back. The
conjugated group $B^{-1}GB$ is the fixed-point group of the form `flagGram s`
for the labels of $\mathcal S$ (`isFormGroup_of s (basis s)
(transportedGram_basis s)`), and `factorClosed_conj` carries its
factor-closedness back to $G$ and the conjugated block subgroups.

## Conjugation lemmas

For a topological group $H$ and $g\in H$:

- `conjugateSubgroup_inf_eq_bot`: if $A\cap B=1$ then
  $gAg^{-1}\cap gBg^{-1}=1$.
- `conjugate_projection_val`: for a semidirect decomposition $P=M\ltimes U$
  (`Aubert.General.IsSemidirectDecomposition`), the Levi projection of the
  conjugated decomposition (`IsSemidirectDecomposition.conjugate g`) sends $x$
  to $g\,\pi(g^{-1}xg)\,g^{-1}$, where $\pi$ is the Levi projection of $P$. The
  proof checks the characterization `projection_eq_iff`.
- `hasFactorBasis_conj`: if every neighbourhood of $1$ contains an open subgroup
  $K$ each of whose elements is a product $ab$ with $a\in A\cap K$,
  $b\in B\cap K$, then the same holds for $gAg^{-1}$ and $gBg^{-1}$: take
  $gKg^{-1}$ for a $K$ inside the preimage of the neighbourhood under
  $x\mapsto gxg^{-1}$.

## Closedness

`isClosed_standardParabolic`: $BP_{\mathcal S}B^{-1}$ is closed in $H$, as a
conjugate (`Aubert.General.isClosed_conjugateSubgroup`) of the closed subgroup
$P_{\mathcal S}$ (`BlockShape.isClosed_parabolic`), and $P$ is its preimage
under the inclusion $G\to H$. The domain $N'$ is closed by
`isClosed_cellDomain`. `closedStatement` combines the two.

## Continuity of the Levi projection

`continuous_standardParabolic_projection`. The decomposition
$P=M\ltimes N$ of the datum (`MatrixModel.semidirect s`) is the restriction to
$G$ of the conjugate by $B$ of
$P_{\mathcal S}=M_{\mathcal S}\ltimes N_{\mathcal S}$
(`BlockShape.generalSemidirectDecomposition`); $G$ contains both factors of
each of its elements of $BP_{\mathcal S}B^{-1}$ (`factorClosed_conj` applied to
`IsFormGroup.factorClosed_levi`). The lemma
`CellCriteria.continuous_projection_comap` reduces continuity of the
restricted projection to continuity of the conjugated projection
$BP_{\mathcal S}B^{-1}\to H$. By `conjugate_projection_val` that map is
$x\mapsto B\,\pi(B^{-1}xB)\,B^{-1}$, and by
`BlockShape.generalSemidirectDecomposition_projection` the projection $\pi$ is
the composite of the continuous maps `leviProjection` and `leviEmbedding`
(`leviProjectionContinuous`, `leviEmbeddingContinuous`). So the conjugated
projection is continuous. `projectionStatement` is this lemma.

## Open kernel of the Whittaker character

`whittaker_val`: the character `whittaker m d ψ` sends $u$ to
$\psi\bigl(\sum_{i<m}u_{i,i+1}\bigr)$; this is the definition, unfolded
through the product of the homomorphisms `coordinate d i`.

`whittakerKernelStatement`. Let $\chi$ be `whittaker m d ψ.complex`, restricted
to $N'$. Each matrix entry is continuous on $N'$ and $\psi$ is continuous, so
$\chi$ is a continuous homomorphism to $\mathbb C^\times$ (continuity into
$\mathbb C^\times$ is tested on the values, `Units.isEmbedding_val₀`). Since
$N'$ is a nonarchimedean topological group, the kernel of such a character is
open (`isOpen_ker_of_continuous_complex_character`).

## The open cell

`exists_parabolic_mul_opposite`, for an arbitrary block shape of
$\mathrm{GL}_N(F)$. Every neighbourhood of $1$ contains a compact open
subgroup $K_0$ with a block Iwahori factorization
$K_0=(K_0\cap\bar N_{\mathcal S})(K_0\cap M_{\mathcal S})(K_0\cap N_{\mathcal S})$
(`BlockShape.exists_compactOpenSubgroup_hasBlockIwahoriFactorization`). For
$k\in K_0$ write $k^{-1}=\bar u\,m\,u$; then $k=(u^{-1}m^{-1})\,\bar u^{-1}$
with $u^{-1}m^{-1}\in K_0\cap P_{\mathcal S}$ and
$\bar u^{-1}\in K_0\cap\bar N_{\mathcal S}$.

`isOpenEmbedding_parabolic_mul_opposite`. The lemma
`CellCriteria.isOpenEmbedding_mul_comap` concludes that multiplication
$P\times\bar N\to G$ is an open embedding from three facts:
$BP_{\mathcal S}B^{-1}\cap B\bar N_{\mathcal S}B^{-1}=1$
(`parabolic_inf_oppositeUnipotentSubgroup` and
`conjugateSubgroup_inf_eq_bot`); $G$ contains both factors of each of its
elements of $BP_{\mathcal S}\bar N_{\mathcal S}B^{-1}$ (`factorClosed_conj`
applied to `IsFormGroup.factorClosed_cell`); and the small factorized
subgroups of `exists_parabolic_mul_opposite`, conjugated by $B$
(`hasFactorBasis_conj`).

`openCellStatement`. The representative $w=$ `long s` satisfies
$n\in N'\iff w^{-1}nw\in\bar N$ (`JacquetCell.mem_domain`). The lemma
`CellCriteria.isOpenEmbedding_conj_cell` turns the open embedding
$P\times\bar N\to G$ into the open embedding $(p,n)\mapsto p\,w^{-1}n$: it is
the composite of the homeomorphism $(p,n)\mapsto(p,w^{-1}nw)$ of $P\times N'$
onto $P\times\bar N$, the open embedding of the big cell, and right
multiplication by $w^{-1}$.

## The integral model

The subgroup $K=$ `integralModel F s` consists of the $g\in G$ with
$B^{-1}gB\in\mathrm{GL}_{2m+2}(\mathcal O_F)$
(`GeneralLinearGroup.integralSubgroup`: entries of the matrix and of its
inverse in $\mathcal O_F$).

- `isOpen_integralModel`: $\mathcal O_F$ is open, so
  $\mathrm{GL}_{2m+2}(\mathcal O_F)$ is open
  (`GeneralLinearGroup.isOpen_integralSubgroup`); $K$ is its preimage under
  the continuous map $g\mapsto B^{-1}gB$ restricted to $G$.
- `isCompact_integralModel`: $\mathcal O_F$ is the closed unit ball, compact
  by local compactness of $F$, so $\mathrm{GL}_{2m+2}(\mathcal O_F)$ is
  compact (`GeneralLinearGroup.isCompact_integralSubgroup`). Its preimage under
  the homeomorphism $g\mapsto B^{-1}gB$ of $H$ is compact, and $K$ is the
  preimage of that compact set under the closed embedding $G\to H$
  (`isClosed_points`).
- `long_mem_integralModel`: $B^{-1}wB=TL$ (`long`). The matrix $L$ is the
  monomial matrix with coefficients `longCoeff F (cells s)`, and $T$ is either
  $1$ or `swapMatrix m`, the monomial matrix of a transposition with all
  coefficients $1$. A monomial matrix whose coefficients are $\pm1$ lies in
  $\mathrm{GL}_{2m+2}(\mathcal O_F)$ (`monomial_mem_integralSubgroup`: it and
  its inverse have entries in $\{0,\pm1\}$), and so does the product $TL$.

`longCoeff_eq_or`: each coefficient of $L$ is $\pm1$. The coefficient is the
product of `SplitBC.longCoeff .sp F c y` and `signFix F c y`. For the
symplectic family `pinScale` and `pinSign` are $1$, so in each case of its
definition the first factor is a power of $-1$; the second factor is a product
of two signs by definition. `sign_mul` multiplies the signs.

`integralModelStatement` combines the three facts.
