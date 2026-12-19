# Proof of the open-cell hypotheses for p-adic Sp and odd SO

This module proves the five propositions of
[`SplitBCOpenCellStatement`](SplitBCOpenCellStatement.md):
`closedStatement`, `openCellStatement`, `integralModelStatement`,
`whittakerKernelStatement` and `projectionStatement`, and their conjunction
`OpenCellHypothesesStatement` as `openCellHypothesesStatement`, by pairing the
five theorems. Throughout, $F$ is a
p-adic field with its canonical topology, $G$ is `SplitBC.points b n F.Carrier`
inside $H=\mathrm{GL}_d(F)$ ($d=2n$ for $\mathrm{Sp}$, $d=2n+1$ for odd
$\mathrm{SO}$), and $c$ is a set of cuts. The block shape $\mathcal S$ is
`shape (cutLabel b c)`, so that $P=G\cap P_{\mathcal S}$, $M=G\cap M_{\mathcal S}$,
$N=G\cap N_{\mathcal S}$ and $\bar N=G\cap\bar N_{\mathcal S}$, where
$P_{\mathcal S}$, $M_{\mathcal S}$, $N_{\mathcal S}$, $\bar N_{\mathcal S}$ are
the block upper triangular, block diagonal, block unipotent upper and block
unipotent lower subgroups of $H$ (`BlockShape.parabolic`, `leviSubgroup`,
`unipotentSubgroup`, `oppositeUnipotentSubgroup`).

The source of the statements is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §§1.7–1.8, Appendix D.2 and A.3; see the statement page.
The proofs below are the standard arguments for the big cell and for lattice
stabilizers, written for the matrix realization of the Library.

## Closedness

`isClosed_standardParabolic`: $P$ is the preimage under the inclusion
$G\to H$ of the closed subgroup $P_{\mathcal S}$
(`BlockShape.isClosed_parabolic`), hence closed. The integration domain $N$
is closed by the field `closed` of the parabolic datum `standardParabolic F c`.

## Continuity of the Levi projection

`continuous_standardParabolic_projection`. The decomposition
$P=M\ltimes N$ of the datum is obtained from the decomposition
$P_{\mathcal S}=M_{\mathcal S}\ltimes N_{\mathcal S}$ of $H$
(`BlockShape.generalSemidirectDecomposition`) by restriction to $G$, using
that $G$ contains both factors of each of its elements of $P_{\mathcal S}$
(`IsFormGroup.factorClosed_levi`). The lemma
`CellCriteria.continuous_projection_comap` reduces continuity of the
restricted projection to continuity of the projection
$P_{\mathcal S}\to M_{\mathcal S}\subseteq H$. By
`BlockShape.generalSemidirectDecomposition_projection` that map is the
composite of the block-diagonal projection `leviProjection` and the
embedding `leviEmbedding`, both continuous (`leviProjectionContinuous`,
`leviEmbeddingContinuous`).

## Open kernel of the generic character

`whittakerKernelStatement`. Let $\chi$ be the generic character
`whittaker b n ψ.complex`, restricted to $N$. By `whittaker_val`,
$\chi(u)=\psi\bigl(\sum_{i<n}u_{r(i),s(i)}\bigr)$, where $r(i)$ and $s(i)$ are
the row and the column of the $i$-th simple root entry (`row`, `nextCol`).
Each matrix entry is continuous on $N$ and $\psi$ is continuous, so $\chi$
is a continuous homomorphism to $\mathbb C^\times$. Since $N$ is a
nonarchimedean topological group, the kernel of such a character is open
(`isOpen_ker_of_continuous_complex_character`: an open subgroup inside the
neighbourhood $|\chi-1|<1/2$ maps into a subgroup of $\mathbb C^\times$ inside
that disc, which is trivial).

## The open cell

`exists_parabolic_mul_opposite`. Every neighbourhood of $1$ in $H$ contains
a compact open subgroup $K_0$ with a block Iwahori factorization
$K_0=(K_0\cap\bar N_{\mathcal S})(K_0\cap M_{\mathcal S})(K_0\cap N_{\mathcal S})$
(`BlockShape.exists_compactOpenSubgroup_hasBlockIwahoriFactorization`).
For $k\in K_0$ write $k^{-1}=\bar u\,m\,u$ in this factorization; then
$k=(u^{-1}m^{-1})\,\bar u^{-1}$ with $u^{-1}m^{-1}\in K_0\cap P_{\mathcal S}$
and $\bar u^{-1}\in K_0\cap\bar N_{\mathcal S}$. So arbitrarily small open
subgroups of $H$ are products of their parts in $P_{\mathcal S}$ and
$\bar N_{\mathcal S}$.

`isOpenEmbedding_parabolic_mul_opposite`. The lemma
`CellCriteria.isOpenEmbedding_mul_comap` concludes that multiplication
$P\times\bar N\to G$ is an open embedding from three facts:
$P_{\mathcal S}\cap\bar N_{\mathcal S}=1$
(`parabolic_inf_oppositeUnipotentSubgroup`); $G$ contains both factors of
each of its elements of $P_{\mathcal S}\bar N_{\mathcal S}$
(`IsFormGroup.factorClosed_cell`); and the small factorized subgroups above.
Injectivity follows from the trivial intersection. For openness, the image of
a neighbourhood $(p\,(U\cap P))\times((U\cap\bar N)\,v)$ contains
$p\,(K_0\cap G)\,v$ for a factorized $K_0$ inside $U$, which is a
neighbourhood of $pv$ in $G$; this gives both openness of the map and
continuity of its inverse.

`openCellStatement`. The representative $w=$ `long` of the Jacquet cell
satisfies $n\in N\iff w^{-1}nw\in\bar N$ (`JacquetCell.mem_domain`). The
lemma `CellCriteria.isOpenEmbedding_conj_cell` then turns the open embedding
$P\times\bar N\to G$ into the open embedding
$(p,n)\mapsto p\,w^{-1}n$: it is the composite of the homeomorphism
$(p,n)\mapsto(p,w^{-1}nw)$ of $P\times N$ onto $P\times\bar N$, the open
embedding of the big cell, and right multiplication by $w^{-1}$.

## The integral model

Let $D$ be the diagonal matrix `latticeScale b F.Carrier`, with entry
`pinScale` at the coordinates $y>n$ (numbered from zero) and $1$ elsewhere;
`pinScale` is $1$ for $\mathrm{Sp}$, so that $D=1$ there, and $2$ for odd
$\mathrm{SO}$. The subgroup $K$ = `integralModel F b n`
consists of the $g\in G$ with $D^{-1}gD\in\mathrm{GL}_d(\mathcal O_F)$
(`GeneralLinearGroup.integralSubgroup`: entries of the matrix and of its
inverse in $\mathcal O_F$).

- `isOpen_integralModel`: $\mathcal O_F$ is open, so
  $\mathrm{GL}_d(\mathcal O_F)$ is open
  (`GeneralLinearGroup.isOpen_integralSubgroup`); $K$ is its preimage under
  the continuous map $g\mapsto D^{-1}gD$ restricted to $G$.
- `isCompact_integralModel`: $\mathcal O_F$ is the closed unit ball, compact
  by local compactness of $F$, so $\mathrm{GL}_d(\mathcal O_F)$ is compact
  (`GeneralLinearGroup.isCompact_integralSubgroup`). Its preimage under the
  homeomorphism $g\mapsto D^{-1}gD$ of $H$ is compact, and $K$ is the preimage
  of that compact set under the closed embedding $G\to H$
  (`isClosed_points`).
- `long_mem_integralModel`: `long b F c` is the monomial matrix with
  permutation $\sigma$ = `longPermOf b c` and coefficients
  $a_y$ = `longCoeff b F c y`, that is, $w e_y=a_y e_{\sigma(y)}$. Conjugation
  by a diagonal matrix rescales entries (`diagonal_conj_apply`), so
  $D^{-1}wD$ is monomial with coefficients $d_{\sigma(y)}^{-1}a_yd_y$, and its
  inverse is monomial with the inverse coefficients. Each rescaled coefficient
  is $\pm1$ (`scaled_longCoeff_eq_or`), so both matrices have entries in
  $\{0,\pm1\}\subseteq\mathcal O_F$.

`scaled_longCoeff_eq_or` is a case distinction on the label $\ell(y)$ of the
coordinate $y$ (`cutLabel b c`), using that $\sigma$ negates labels
(`lab_longPerm`). A negative label lies in the first $n$ coordinates
(scale $1$) and is sent to a positive label (scale `pinScale`,
`scale_of_cutLabel_pos`); there the closed-form coefficient is a sign times
`pinScale`. A zero label is fixed by $\sigma$
(`longPerm_eq_self_iff`) and has coefficient
$(-1)^{\#\{x:\ell(x)<0\}}$. A positive label is sent to a negative one, and
its coefficient is `pinSign` times a sign times `pinScale`$^{-1}$, where
`pinSign` is $\pm1$ (`pinSign_eq_or`). In each case the scales cancel.

`integralModelStatement` combines the three facts; $K$ does not depend on $c$.
