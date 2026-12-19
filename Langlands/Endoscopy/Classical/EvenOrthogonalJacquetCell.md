# Parabolic and Jacquet data for p-adic quasi-split SO(2m+2)

Let $F$ be a p-adic field (`PadicField p`) with its canonical topology (scope
`Langlands.PadicField.CanonicalLocalField`), $m\ge0$ and $d\in F^\times$. Let
$G$ be `EvenOrthogonal.MatrixModel.points m d`, the quasi-split
$\mathrm{SO}_{2m+2}(F)$ of discriminant $d$ in the matrix model of
`Langlands.Endoscopy.Classical.EvenOrthogonalMatrixModel`. Both cases are
covered: $d$ a square (split binary plane, flags may have a wing) and $d$ not a
square. This module equips $G$ with the structures of the abstract intertwining
interface `Langlands.Endoscopy.GenericIntertwining`. It follows
`Langlands.Endoscopy.Classical.SplitBCJacquetCell`, which does the same for
$\mathrm{Sp}_{2n}$ and $\mathrm{SO}_{2n+1}$.

## Topology and measure

`isClosed_points` proves that $G$ is closed in $\mathrm{GL}_{2m+2}(F)$: the
conditions ${}^tgJg=J$ and $\det g=1$ are preimages of points under continuous
maps. Give $G$ the subspace topology. The scope
`Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints` provides
`locallyCompactSpace`, `totallyDisconnectedSpace`, `nonarchimedeanGroup`,
`measurableSpace` (the Borel $\sigma$-algebra) and `borelSpace`, with the same
proofs as for $\mathrm{Sp}_{2n}$. `IsTopologicalGroup` and `T2Space` come from
the subgroup structure.

## Parabolic data

Fix a standard flag `s : EvenOrthogonal.StandardFlag m d`, with cuts $c$ and
optional wing $r$. Let $B=$ `basis s`, $T=$ `turn s` and let $P$, $M$, $N$,
$\bar N$ be the block subgroups of $\mathrm{GL}_{2m+2}(F)$ for the label shape
`SelfDualBlocks.shape (SplitBC.cutLabel .sp (cells s))`. Without wing $B=T=1$.
`standardParabolic F s` is the `GenericIntertwining.Parabolic G` with:

- `P` $=BPB^{-1}\cap G$, the stabilizer in $G$ of the isotropic flag of `s`;
- `M` $=BMB^{-1}\cap G$, its block Levi subgroup;
- `N` $=BNB^{-1}\cap G$, its unipotent radical;
- `split`: the semidirect decomposition `MatrixModel.semidirect s`;
- `closed`: $BNB^{-1}\cap G$ is closed, since a conjugate of a closed subgroup
  is closed (`Aubert.General.isClosed_conjugateSubgroup`).

The identification of `P` with a stabilizer, and of `M` with a product
$\mathrm{GL}_{k_1}\times\dots\times\mathrm{GL}_{k_r}\times G_0$, explains the
definition. This module proves neither.

## Jacquet cell

`jacquetCell F s` is the `GenericIntertwining.JacquetCell` for the maximal
unipotent subgroup `MatrixModel.unipotent m d` of upper unipotent elements of
$G$. Its fields are:

- `opp` $=B\bar NB^{-1}\cap G$, the opposite radical;
- `long` $=$ `MatrixModel.long s` $=B\,T\,L\,B^{-1}$, where $L$ is
  `longMatrix F (cells s)`;
- `domain` $=$ `cellDomain F s` $=(BT)N(BT)^{-1}\cap G$. The identity
  $n\in\mathrm{domain}\iff\mathrm{long}^{-1}\,n\,\mathrm{long}\in\mathrm{opp}$
  holds because $B^{-1}\,\mathrm{long}^{-1}\,n\,\mathrm{long}\,B=
  L^{-1}\big((BT)^{-1}n(BT)\big)L$ and $L$ reverses the labels
  (`longMatrix_isReversing`,
  `SelfDualBlocks.IsReversing.conj_mem_oppositeUnipotentSubgroup_iff`);
- `le`: the domain lies in the maximal unipotent subgroup
  (`cellDomain_le_unipotent`, from `mem_upperUnipotent_of_conj`);
- `μ` $=$ `cellHaar F s`, the Haar measure of the locally compact group
  `cellDomain F s` (`isClosed_cellDomain`, `locallyCompactSpace_cellDomain`,
  `isHaarMeasure_cellHaar`).

If $T=1$, the domain is the unipotent radical `N` of `standardParabolic F s`.
If $T$ is the exchange of the two isotropic axes ($m$ even, flag with wing
$r$), then $BT$ is the wing basis of $-r$. The domain is then the unipotent
radical of the flag with the same cuts and the wing $-r$. This module does not
prove that identification.

## Integral model

`integralModel F s` is the subgroup of $g\in G$ with $B^{-1}gB\in
\mathrm{GL}_{2m+2}(\mathcal O_F)$, where $\mathcal O_F$ is the valuation ring
`(ValuativeRel.valuation F.Carrier).integer`. It is the stabilizer in $G$ of the
lattice $B\,\mathcal O_F^{2m+2}$. Since $B^{-1}\,\mathrm{long}(s)\,B=TL$ is a
monomial matrix with coefficients $\pm1$, this subgroup is meant to contain
`long s`. This module defines the subgroup only. It proves neither its
compactness and openness nor that it contains `long s`.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3: §1.2
(quasi-split even orthogonal groups, standard parabolic subgroups and the
Whittaker datum), §§1.7–1.8 (the Jacquet integral and the representative of
$w_0w_0^M$), Appendix D (the continuation argument that uses the open Bruhat
cell), A.3 (matrix realization). The flag-dependent lattice
$B\,\mathcal O_F^{2m+2}$ is internal to the Library.
