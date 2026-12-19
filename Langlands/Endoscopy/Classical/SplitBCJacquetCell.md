# Parabolic and Jacquet data for p-adic Sp and odd SO

Let $F$ be a p-adic field (`PadicField p`) with its canonical topology (scope
`Langlands.PadicField.CanonicalLocalField`). Let $G$ be
`SplitBC.points b n F.Carrier`, that is $\mathrm{Sp}_{2n}(F)$ or
$\mathrm{SO}_{2n+1}(F)$ in the antidiagonal realization of AGIKMS A.3. This
module equips $G$ with the structures of the abstract intertwining interface
`Langlands.Endoscopy.GenericIntertwining`.

## Topology and measure

A p-adic field has characteristic zero (`padic_charZero`), so $2\ne0$
(`padic_neZero_two`) and the long representatives of
`Langlands.Endoscopy.Classical.SplitBCParabolic` are available.

`isClosed_points` proves that $G$ is closed in $\mathrm{GL}_d(F)$. The
condition ${}^tgQg=Q$ and, for $\mathrm{SO}$, the condition $\det g=1$ are
preimages of points under continuous maps. Give $G$ the subspace topology. The
scope `Langlands.Endoscopy.SplitBC.PadicPoints` provides:

- `locallyCompactSpace`: $G$ is a closed subgroup of the locally compact
  group $\mathrm{GL}_d(F)$;
- `totallyDisconnectedSpace`: $G$ is a subspace of a totally disconnected
  space;
- `nonarchimedeanGroup`: a neighbourhood of $1$ in $G$ contains the trace of a
  neighbourhood of $1$ in $\mathrm{GL}_d(F)$, hence the trace of an open
  subgroup of $\mathrm{GL}_d(F)$;
- `measurableSpace` and `borelSpace`: the Borel $\sigma$-algebra of $G$.

`IsTopologicalGroup` and `T2Space` come from the subgroup structure.

## Parabolic data

Let $c$ be a set of cuts $0<e_1<\dots<e_r\le n$, with labels `cutLabel b c` as
in `SplitBCParabolic`. `standardParabolic F c` is the
`GenericIntertwining.Parabolic G` with:

- `P` $=P\cap G$, the block upper triangular elements of $G$, which is the
  stabilizer of the isotropic flag $V_{e_1}\subset\dots\subset V_{e_r}$;
- `M` $=M\cap G$, the block diagonal elements of $G$. These are the matrices
  $\mathrm{diag}(g_1,\dots,g_r,g_0,g_r^*,\dots,g_1^*)$ with $g_i\in
  \mathrm{GL}_{e_i-e_{i-1}}(F)$ and $g_0$ in the group of the same family of
  rank $n-e_r$;
- `N` $=N\cap G$, the block unipotent upper triangular elements of $G$;
- `split`: $P_G=M_G\ltimes N_G$, from `SelfDualBlocks.IsFormGroup.semidirect`;
- `closed`: $N_G$ is closed, as the preimage of the closed block unipotent
  subgroup of $\mathrm{GL}_d(F)$.

Here $P$, $M$ and $N$ are the block subgroups of $\mathrm{GL}_d(F)$ for the
label shape `SelfDualBlocks.shape (cutLabel b c)`. The description of $M_G$
in the second item explains the definition. This module does not prove it.

## Jacquet cell

`jacquetCell F c` is the `GenericIntertwining.JacquetCell` for the maximal
unipotent subgroup `SplitBC.unipotent b n F.Carrier` of upper unipotent
elements of $G$. Its fields are:

- `opp` $=\bar N\cap G$, the opposite block unipotent radical;
- `long` $=$ `SplitBC.long b F.Carrier c`, the monomial representative of
  $w_0w_0^M$ from `SplitBCParabolic`;
- `domain` $=N_G$. The required identity
  $n\in N_G\iff \mathrm{long}^{-1}\,n\,\mathrm{long}\in\bar N_G$ holds because
  `long` reverses the labels
  (`IsReversing.conj_mem_oppositeUnipotentSubgroup_iff`);
- `le`: $N_G$ lies in the maximal unipotent subgroup
  (`unipotentSubgroup_comap_le_unipotent`);
- `μ` $=$ `unipotentHaar F c`, the Haar measure `MeasureTheory.Measure.haar`
  of the locally compact group $N_G$ (`locallyCompactSpace_unipotentComap`,
  `isHaarMeasure_unipotentHaar`).

The coefficients of `long` agree with the Tits representative of $w_0w_0^M$
for the pinning of `Langlands.Endoscopy.Classical.SplitBC`. Here the Tits
representative is the product of $x_\alpha(1)x_{-\alpha}(-1)x_\alpha(1)$ along
a reduced word. A computation in exact rational arithmetic confirmed the
agreement for both families, all ranks $n\le5$ and all sets of cuts. The Lean
files do not state or prove this identification.

## Integral model

`integralModel F b n` is the subgroup of $g\in G$ with $D^{-1}gD\in
\mathrm{GL}_d(\mathcal O_F)$, where $D=$ `latticeScale b F.Carrier` and
$\mathcal O_F$ is the valuation ring `(ValuativeRel.valuation F.Carrier).integer`.
It is the stabilizer in $G$ of the lattice $D\,\mathcal O_F^d$: this is
$\mathcal O_F^{2n}$ for $\mathrm{Sp}_{2n}$ and
$\mathcal O_F^{n}\oplus\mathcal O_F\oplus(2\mathcal O_F)^{n}$ for
$\mathrm{SO}_{2n+1}$. The scaling is needed for $\mathrm{SO}_{2n+1}$ because the
pinned representatives have entries $\pm2$ and $\pm\tfrac12$. These are not
integral when $p=2$. This module defines the subgroup only. It proves neither
its compactness and openness nor that it contains `long`.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3: §1.2
(standard parabolic subgroups and Whittaker datum), §§1.7–1.8 (the Jacquet
integral and the representative of $w_0w_0^M$), Appendix D (the continuation
argument that uses the open Bruhat cell), A.3 (matrix realization and
pinning). The lattice scaling for $\mathrm{SO}_{2n+1}$ is internal to the
Library.
