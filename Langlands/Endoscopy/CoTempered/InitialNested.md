# Positive segments with a common endpoint

`InitialNestedStatement` gives a reduction for the ordered induction used in the initial case of AGIKMS, Lemma 7.2.2(2) (pp. 122–124), in §7.3. It is a consequence of the one-line reconstruction mechanism, formulated here to control which orders of segments need consideration.

For a half-segment of length $l$ and doubled midpoint $m$, the lower endpoint is $(m-l+1)/2$. Thus `Nested M` asserts that every segment of the positive multisegment $M$ starts at zero. On each line any two such segments are comparable by inclusion. `At S q` requires this shape for every standard module of $q$ whose residual class comes from a table occurrence.

Assume the Jacquet projection statement, comparison of standard modules, support of all the Aubert images, fixedness in the discrete case and transport of positive Jacquet multiplicities. `InitialNested.Inputs` asks for the derivative criterion, odd lengths on lines containing length one at reduced occurrences, the highest zero derivative and its Aubert transport on lines with repeated length one, and the absence and pair restriction assumptions of `InitialPacking.Inputs`. In the remaining models hypothesis one may assume `At S (A τ.code)` for the smaller reduced occurrence $τ$.

The conclusions are `At S (A σ.code)` for every reduced occurrence $σ$ and all of `InitialPacking.Inputs`, including its models clause without this extra premise. The shape refers to the positive data. The corresponding factors in the opposite induction end at zero.
