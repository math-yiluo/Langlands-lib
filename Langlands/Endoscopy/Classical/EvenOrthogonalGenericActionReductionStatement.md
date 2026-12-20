# Reduction of the generic-action comparison for p-adic quasi-split SO(2m+2)

`Langlands.Endoscopy.EvenOrthogonal.MatrixModel.GenericActionReductionStatement` is the
implication

$$
\texttt{Tempered.ClassicalGenericActionStatement} \;\Longrightarrow\;
\texttt{EvenOrthogonal.MatrixModel.GenericActionStatement},
$$

with both statements taken at the same twenty universe levels.

`Langlands.Endoscopy.Tempered.ClassicalGenericActionStatement` is the conditional comparison
behind the assumption on the generic constituent in Theorem D.2.1 of AGIKMS, stated for an
abstract induced model $P$, unipotent subgroup $U$, generic character $\chi$ and Jacquet cell
$C$. `Langlands.Endoscopy.EvenOrthogonal.MatrixModel.GenericActionStatement` (in
`Langlands.Endoscopy.Classical.EvenOrthogonalGenericActionStatement`) is its specialization to
the quasi-split group $\mathrm{SO}_{2m+2}(F)$ of discriminant $d$ over a p-adic field $F$ in the
Library's matrix model: $P$ is `standardParabolic Fp flag`, $U$ is `unipotent rank disc`, $\chi$
is `whittaker rank disc ψW.complex` and $C$ is `jacquetCell Fp flag`, and the hypotheses on the
open Bruhat cell and on smoothness of the inflated translated representation are omitted. The
page of that module describes the specialization in detail; by Remark D.2.2 of AGIKMS the
orthogonal group $\mathrm{O}_{2n}$ is treated through $\mathrm{SO}_{2n}$.

The implication holds because the omitted hypotheses are facts about these data: the closedness,
open-cell and kernel facts and continuity of the Levi projection are the content of
`EvenOrthogonal.MatrixModel.OpenCellHypothesesStatement` (in
`Langlands.Endoscopy.Classical.EvenOrthogonalOpenCellStatement`), and smoothness of the
inflation of `w.act (π a)` to $P$ follows from admissibility of `π a`, continuity of the inverse
Levi conjugation `w.levi.symm` and continuity of the Levi projection. This module states the
implication and does not prove it.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, Theorem D.2.1 and the discussion preceding it
(pp. 181–182) and Remark D.2.2. The reduction from the general statement to the Library's
matrix model is internal to the Library.
