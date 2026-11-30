# Proof of Laumon's Proposition (2.1.2.7)

`swanOneTensor` proves `SwanOneTensorStatement` (Laumon 1987, Proposition (2.1.2.7),
pp. 153–154, in the Lean form described on the page of
`Langlands.Correspondence.Laumon.SlopeCalculus`), in all universes `u₁, u₂, u₃, u₄` of the
fields, the group `H` and the carrier.

## Proof

The theorem `swanOneTensor_of_slopes` of
`Langlands.Correspondence.Laumon.SwanOneTensorReduction` derives `SwanOneTensorStatement` from
three statements; the page of that module describes the argument. Each of them is supplied
here by a proof in the Library:

* `SlopesExactStatement.{u₁,u₂,u₃,u₄}` by `slopesExact`
  (`Langlands.Correspondence.Laumon.SlopesProof`);
* `IrreducibleSingleSlopeStatement.{u₁,u₂,u₃,0}`, in the universe `0` of the carrier of
  `ladicCharacterLine`, by `irreducibleSingleSlope_of_slopesExact`
  (`Langlands.Correspondence.Laumon.IrreducibleSingleSlopeReduction`) applied to `slopesExact`
  in the universes `u₁, u₂, u₃, 0`;
* `SlopeIntegralityStatement.{u₁,u₂,u₃,u₄}` by `slopeIntegralityReduction`
  (`Langlands.Correspondence.Laumon.SlopeIntegralityReduction`) applied to three proofs:
  `slopesExact`, `finiteInertiaPositiveBreakModel`
  (`Langlands.Correspondence.Laumon.FiniteInertiaPositiveBreakModelProof`, the finite-image
  model of the positive breaks, Laumon (2.1.2.4)–(2.1.2.6)) and
  `Langlands.Ramification.Local.finiteInertiaSwanIntegrality`
  (`Langlands.LocalFactor.Ramification.LocalSwanIntegralityProof`, the integrality of the Swan
  conductor of finite inertia, Serre, *Local Fields*, VI §2, Theorem 1 and Corollary 1′).

The universe arguments of these proofs are fixed by unification with the hypotheses of
`swanOneTensor_of_slopes` and `slopeIntegralityReduction`.

## Declarations used

The module imports the six modules named above and declares only `swanOneTensor`. The theorem
depends only on `propext`, `Classical.choice` and `Quot.sound`.
