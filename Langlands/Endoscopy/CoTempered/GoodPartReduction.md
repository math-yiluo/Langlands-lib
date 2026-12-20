# Transfer of the scalar equation to good parity

`GoodPartReductionStatement` formalizes the reduction in AGIKMS, Lemma 7.1.1, pp. 119–120, for a [marked packet occurrence](StarPacketFamily.md). The inducing classical parameter has a good part and a discarded part $\beta\oplus{}^c\beta^\vee$. The distinguished general linear block of the maximal induction is separate from this decomposition. The reduction retains that block even if its type differs from that of the group.

## Inputs

Use the [range of the parameter catalog](GoodPartKeys.md), the [block trace catalog](GoodPartValues.md), and the [GL and parameter models for the discarded half](GoodPartEndpoint.md). The parameter argument uses complete reducibility of the L-representations over the common Weil–Deligne group and [multiplicativity of gamma factors](../Parameter/SumGamma.md). These are hypotheses of this formulation.

For any presentation of the smaller maximal induction satisfying `GoodPart`, `GoodPartInductions` supplies the following data.

* The smaller inducing key has a block presentation. The smaller induction has a realized splitting. The two splittings satisfy the [standard module and embedding criteria](HighlyNonTempered.md).
* The [vertical inductions](GoodPartLift.md) use the same GL head on the inducing and ambient packets. These inputs include tempered branching in the swapped coordinates, compatibility with Aubert duality and exchange of the two inductions. Standard data for the larger inducing representation are unique for the specified groups.
* The lower tempered packet has the indicated family and, for odd Arthur length, is obtained by deleting blocks of other type from the original residual packet. For each smaller inducing occurrence whose vertical induction is the original inducing class, one has an ordinary standard module, a tempered packet label with parameter coordinates, and the tempered induction diagram `CentralInductions`. Its ordinary packet support condition applies **if** the original tempered class occurs in the central induction. It then adds the central segments and their conjugate duals to the smaller ordinary parameter at the level of blocks.

These inputs do not select an inducing occurrence, the smaller HNT summand, or the contributing central constituent. At the split plane, where the Levi convention excludes the smaller presentation, the separate [endpoint hypotheses](GoodPartEndpoint.md) concern the smaller ambient packet alone.

## Outputs

In the presentation case `GoodPartImage` records the smaller co-tempered keys, the empty other-type part of the smaller inducing key, a new `StarMarked`, the two actual induction equivalences on labels, the standard shift, the central coefficients, and agreement of pairings on matching generators in all three packets. It identifies the retained field coordinates, Weil and segment representatives, and standard data of the new mark. For the inducing dimension it gives $n=2\dim\beta+n_{\rm good}$ and $n_{\rm good}\le n$.

The same $\beta$ realizes both the discarded block list and its GL segment list. Pointwise on the common Weil–Deligne group, both the difference of associated Arthur characters and the difference of ordinary L-characters equal $\chi_\beta+\chi_{{}^c\beta^\vee}$. The gamma quotients agree as punctured germs at zero, with unit germ when $n_{\rm good}=0$. The ambient scalar values agree, as do the residual values for odd length. Thus the original and smaller `StarData.Equation` predicates are equivalent.

The alternative conclusion at length one and good dimension zero gives the standard shift, agreement of the original ambient and residual pairings, equality of the two inducing L-classes, a unit germ and the original equation directly.
