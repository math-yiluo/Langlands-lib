# Reduction of the generic-action comparison for p-adic Sp and odd SO

`Langlands.Endoscopy.SplitBC.GenericActionReductionStatement` is the implication

$$
\texttt{Tempered.ClassicalGenericActionStatement} \;\Longrightarrow\;
\texttt{SplitBC.GenericActionStatement},
$$

with both statements taken at the same twenty universe levels.

`Langlands.Endoscopy.Tempered.ClassicalGenericActionStatement` is the conditional comparison
behind the assumption on the generic constituent in Theorem D.2.1 of AGIKMS, stated for an
abstract induced model $P$, unipotent subgroup $U$, generic character $\chi$ and Jacquet cell
$C$. `Langlands.Endoscopy.SplitBC.GenericActionStatement` (in
`Langlands.Endoscopy.Classical.SplitBCGenericActionStatement`) is its specialization to the split
groups $\mathrm{Sp}_{2n}(F)$ and $\mathrm{SO}_{2n+1}(F)$ over a p-adic field $F$: $P$ is
`standardParabolic (b := fam) Fp cut`, $U$ is `unipotent fam rank Fp.Carrier`, $\chi$ is
`whittaker fam rank ψW.complex` and $C$ is `jacquetCell (b := fam) Fp cut`, and the hypotheses on
the open Bruhat cell and on smoothness of the inflated translated representation are omitted.
The page of that module describes the specialization in detail.

The implication holds because the omitted hypotheses are facts about these data: the closedness,
open-cell and kernel facts and continuity of the Levi projection are the content of
`SplitBC.OpenCellHypothesesStatement` (in `Langlands.Endoscopy.Classical.SplitBCOpenCellStatement`),
and smoothness of the inflation of `w.act (π a)` to $P$ follows from admissibility of `π a`,
continuity of the inverse Levi conjugation `w.levi.symm` and continuity of the Levi projection.
This module states the implication and does not prove it.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, Theorem D.2.1 and the discussion preceding it
(pp. 181–182). The reduction from the general statement to the Library's model of these groups is
internal to the Library.
