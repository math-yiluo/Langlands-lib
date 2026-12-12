# The Weil sheaf of a lisse reduction system

`lambdaAdicWeilSheaf` proves `LambdaAdicWeilSheafStatement` of
[`LambdaAdicWeilSheaf`](LambdaAdicWeilSheaf.md): every lisse reduction system on
the geometric fibre has Weil sheaf data that satisfy the stalk compatibilities
(S′) and (S) and the cohomology compatibility (C). This is the construction of
Deligne, *La conjecture de Weil. II*, §1.1.14.

The proof applies `lambdaAdicWeilSheafReduction` of
[`LambdaAdicWeilSheafInputs`](LambdaAdicWeilSheafInputs.md), which derives the
statement from four inputs, to the four theorems that prove them:

- `fibreLattice` ([`LambdaAdicWeilSheafLattice`](LambdaAdicWeilSheafLattice.md))
  proves `FibreLatticeStatement`. The realization of the pulled-back system is a
  lisse sheaf `F₀` in degree zero, and `E(F₀)` is constructible.
- `weilSheafDataOfLattice` ([`LambdaAdicWeilSheafData`](LambdaAdicWeilSheafData.md))
  proves `WeilSheafDataOfLatticeStatement`. Such an `F₀` and an isomorphism of
  the realization with `F₀[0]` give Weil sheaf data.
- `stalkFrobenius`
  ([`LambdaAdicWeilSheafStalkFrobenius`](LambdaAdicWeilSheafStalkFrobenius.md))
  proves `StalkFrobeniusStatement`. Every Weil sheaf data satisfy (S′).
- `cohomologyFrobenius`
  ([`LambdaAdicWeilCohomologyProof`](LambdaAdicWeilCohomologyProof.md)) proves
  `CohomologyFrobeniusStatement`. Every Weil sheaf data satisfy (C).

Inside the reduction, (S) follows from (S′) by `closedPointStalkFrobenius`,
which `LambdaAdicWeilSheafInputs` proves. These steps are Joints 1, 3 and 5 of the
[λ-adic bridge note](../../notes/geometry/lambda-adic-weil-sheaf-bridge.md).

The theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
