# Selected auxiliary factors before and after removal

Fix a finite component of a positive-rank adelic cover, Haar measures on the
two local centres in the restricted product coordinates, and an `IntegralPair`
of auxiliary tests. `KPTraceCoverData.selectedRemoval` proves
`SelectedRemovalStatement`. There are positive scale factors for which the
following assertions hold for all compatible global characters, with local
restrictions as specified and open kernel on the local linear scalars.

* The scaled linear test and the scaled pullback of the anti-genuine
  projection of the covering test are locally constant `LocalTest` factors.
  They satisfy the supercuspidality conditions of `SelectedTest`, and their
  central averages match.
* For every `KPTracePlace.Removal` the same scales give locally constant
  `LocalTest` factors with matching central averages after the cut. The cut
  preserves the original twisted linear weight for every `TwistedModel` and
  the covering weight for every `Term`. The supercuspidality assertion is
  only made for the original pair.

`selected_cut` identifies the two operations in product coordinates. One
sets the scaled linear test to zero where the $n$-th power belongs to the
removal set, and sets the scaled covering test to zero where the projection
belongs to it. Otherwise the values stay unchanged.

## Proof

The matching clause of `IntegralPair` supplies a Haar measure on the local
twisted centre for the scalar Haar measure `μZ`. For any such measures,
`exists_factorScales` applies `exists_kpTrace_selected_factors` to choose
scales independently of the characters and tests. Transport along the local
homeomorphism preserves the test conditions. The kernel projection
preserves supercuspidality by `kpTraceProjectedFactor_supercusp`. It commutes
with the cut because all kernel translates have the same projection.

`Removal.matching` supplies the central matching after the cut. For the
weight equalities, the original pair has vanishing nonelliptic orbital
integrals. Apply `Removal.linear_trace` to the twisted representation,
which is irreducible by equivalence with a character twist of the given
irreducible representation. Apply `Removal.cover_trace` with the prescribed
kernel action of each genuine term.
