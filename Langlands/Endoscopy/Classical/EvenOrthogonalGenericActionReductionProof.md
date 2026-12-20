# The generic-action comparison for p-adic quasi-split SO(2m+2): reduction to the general case

The theorem `Langlands.Endoscopy.EvenOrthogonal.MatrixModel.genericActionReduction` proves
`EvenOrthogonal.MatrixModel.GenericActionReductionStatement`:
`Tempered.ClassicalGenericActionStatement` implies
`EvenOrthogonal.MatrixModel.GenericActionStatement`, its specialization to the standard
parabolic subgroups `standardParabolic Fp flag`, the Jacquet cells `jacquetCell Fp flag` and the
Whittaker character `whittaker rank disc ψW.complex` of the matrix model of quasi-split
$\mathrm{SO}_{2m+2}(F)$ over a p-adic field $F$. The general statement is the premise of the
implication; this module does not prove it.

## The proof

The proof applies the general statement to the same data, with the induced model
`standardParabolic Fp flag`. The first five conclusions are those of the general statement. For
the last one, about `FixesGeneric`, the general statement is applied to the unipotent subgroup
`unipotent rank disc`, the character `whittaker rank disc ψW.complex` and the Jacquet cell
`jacquetCell Fp flag`, and its geometric hypotheses are discharged by theorems of
`Langlands.Endoscopy.Classical.EvenOrthogonalOpenCellProof`:

- `EvenOrthogonal.MatrixModel.closedStatement`: the parabolic subgroup and the integration
  domain of the cell are closed;
- `EvenOrthogonal.MatrixModel.openCellStatement`: the open-cell map is an open embedding;
- `EvenOrthogonal.MatrixModel.whittakerKernelStatement`: the Whittaker character restricted to
  the integration domain has open kernel.

The remaining hypothesis of the general statement, for each induction with a nonzero Whittaker
functional, is smoothness of `(w.act (π a)).comp P.split.projection`. The representation
`w.act (π a)` is `π a` composed with the inverse Levi conjugation `w.levi.symm`, a continuous
map, so `Langlands.isSmooth_comp` (in
`Langlands.Representation.Smooth.Transfer.PullbackProof`) turns the smoothness part of the
admissibility of `π a` into smoothness of `w.act (π a)`. A second application of
`isSmooth_comp`, with continuity of the Levi projection from
`EvenOrthogonal.MatrixModel.projectionStatement`, gives smoothness of the inflation. The other
hypotheses of that case of the general statement are hypotheses of the specialization and are
passed on unchanged.

The elaboration of the final application needs more than the default heartbeat limit, so the
theorem is checked under `set_option maxHeartbeats 1600000`.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, Theorem D.2.1 and Remark D.2.2. The reduction
from the general statement to this group is internal to the Library.
