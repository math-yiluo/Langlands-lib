# From matched Jacquet rows to scalar action on the original packet

`StarMatchedApplicationStatement` is a conditional reduction of the scalar
part of Theorem 1.10.5(2) in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
[Local intertwining relations and co-tempered A-packets of classical groups](https://arxiv.org/abs/2410.13504v3).
It combines the one-summand test of Corollary 6.5.2 (pp. 118–119) and the
induction of §7 with the opposite induction and the maximal reduction.

Fix a local system `L` and group `G`. The packet and tempered inputs, the
tempered pairing bijections, the spectral comparison in the degree range,
ECR2 at the co-tempered parameters of `G` and the standard parameter range
are hypotheses on the original system. Fix the common field and standard
modules, the assigned Aubert family with its label and coordinate comparisons
(`StarRowModels`), and a type naming the Weil labels bijectively.

The remaining comparisons take place on `StarBounded.cut G.degree L`. This
assignment retains all the irreducible classes but omits packet occurrences
above the bound. `StarBranchModels` supplies the Jacquet data and the initial
and recursive models after matching the rows. `SwapAnalysis` and `ChartAnalysis`
provide the analytic and geometric inputs. Each realized one-factor presentation
in range must have `StarOneDiagram`, including standard rows, deletion data
and a diagram for the selected marks on the specified field domain.
`StarMatchedApplicationLemmas` lists the implications used with these inputs.

The conclusions refer to `L`. At every co-tempered key in the induction range,
every realized one-factor presentation and every splitting admits a summand
with the prescribed flip action above each residual occurrence. At `G` the
full `Scalar` relation holds for each co-tempered parameter. The statement
does not assert the distributional relation or construct the comparison inputs.
