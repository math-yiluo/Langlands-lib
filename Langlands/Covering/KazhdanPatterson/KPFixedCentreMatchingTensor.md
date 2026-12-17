# Matching tensors with a common exceptional set

`KPTraceCoverData.HasMatchingTensor` records a pair of compact tensor families locally constant at the finite places. The central averages are spherical units off a finite set $Y$ of finite places. They match pointwise on regular powers at $Y$, satisfy the orbital identities at the remaining finite places, and satisfy `MatchesAtInfinity` at infinity. At some place of $Y$ both central averages have regular elliptic support under projection.

The default is pointwise matching at infinity. `HasOutsideUnits.matchingTensorOfKind` takes either pointwise or orbital matching of the averages and retains the same condition in `HasMatchingTensor`. The pointwise specialization is `HasOutsideUnits.matchingTensor`.

## Choice of the exceptional set

Assume `HasRestrictedAverages`, compatibility of the characters and triviality of the ordinary character on positive real ideles. `HasRestrictedAverages.eventually_units` gives the spherical unit condition on the averages of the prescribed tail factors outside every sufficiently large $Y$. Apply `HasRestrictedPair.outsideUnits` to the averages of the auxiliary tensor from `exists_tame_tensor`. At each place the conclusion includes tameness, so the auxiliary tensor there is exactly the prescribed pair of units. This argument fixes the exceptional set independently of the tests later used there.

## Assembly

`IsTameUnitPair.finiteMatch` uses the spherical orbital transfer hypothesis in rank at least two. The Cartan transfer from `exists_matchingTransfer` sends the linear unit to the covered unit by `kpTraceCartanTransfer.unit`.

`HasOutsideUnits.matchingTensor` assumes the unit condition just described and the prescribed tail outside $Y$. At $Y$ it assumes compact locally constant local tests, matching on regular powers after averaging, and one common elliptic place. At infinity it assumes local tests and matching of the averages. `tensorFactors_of_tail` applies since only $Y$ and the finitely many infinite places can differ from the tail. Local constancy and the orbital identities away from $Y$ follow from the corresponding unit results. This yields `HasMatchingTensor` without a supercuspidality requirement on the local tests.
