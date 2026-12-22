# First derivatives and recursive packet models

`StarRecursiveModelsStatement` is a conditional reduction of the inputs
`StarBranchInputs` for one marked occurrence. It uses the first derivative
in Lemma 7.2.3 and cases (a), (b) and (c) of §§7.4–7.6 of Atobe, Gan,
Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), pp. 124–125
and 129–136. The grouping of hypotheses is internal to the packet table
formalization.

Fix a local system, a marked case, a parabolic system, a Jacquet table
with its preceding derivative rule and a swap on that table. The initial
ordinary row and its same-type comparison are supplied under the almost
supercuspidal hypothesis. In its complement `StarRecursiveModels` asks for

* a `StarFirstModel` of the corresponding tempered occurrence, with the
  supercuspidal twist decomposition, reflection of exponents under Aubert
  duality, Casselman's inequality, the parity and support conditions, and
  detection of occurrence by the first Jacquet operator,
* a full model or an empty residual endpoint in case (a), and a model for
  the preceding derivative in case (b), each at the output with the indicated
  residual parameter,
* the mixed lift of case (c).

Given the comparison implications in `StarModelLemmas`, the shape,
direct-sum and Jacquet criterion statements, these data give the initial
rows, a first derivative witness realization and the three lifts needed by
`StarBranchInputs`. The swap determines the first parameter and the table
supplies the top powers. The statement leaves the representation comparisons
and existence of the models as hypotheses.
