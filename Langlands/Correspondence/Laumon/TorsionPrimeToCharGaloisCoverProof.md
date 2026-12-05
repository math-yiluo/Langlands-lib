# The prime-to-ℓ Galois cover Euler characteristic formula

`torsionPrimeToCharGaloisCover` proves `TorsionPrimeToCharGaloisCoverStatement`, the
finite-coefficient Euler characteristic formula for sheaves trivialized by a Galois cover of
order prime to `ℓ`. The statement adapts to compact supports over a finite field the scalar
formula that Raynaud obtains by taking invariants in the equivariant identity of Lemme 2
(Raynaud 1965, §4, p. 137). The page of `TorsionPrimeToCharGaloisCoverReduction` describes this
adaptation.

## Proof

The proof applies `torsionPrimeToCharGaloisCoverReduction`. That theorem derives the target from
four comparisons, and each comes from a theorem in the Library:

1. the finite direct image comparison `TorsionFinitePushforwardStatement`, proved by
   `torsionFinitePushforward`;
2. the Galois cover induction comparison `GaloisCoverInductionStatement`, proved by
   `galoisCoverInduction`;
3. the cyclic twist comparison `CyclicGaloisCoverCompactEulerTwistStatement`;
4. the boundary module comparison `GaloisCoverBoundaryModuleStatement`, proved by
   `galoisCoverBoundaryModule`.

The cyclic twist comparison is derived inside the proof:

- `monodromyLatticeEulerCharacteristic` proves `MonodromyLatticeEulerCharacteristicStatement`.
  From it `latticeReductionModelReduction` produces the lattice-reduction model.
- `latticeReductionEulerCharacteristicReduction` combines this model with
  `finiteLocallyConstantGenericIso` and yields `LatticeReductionEulerCharacteristicStatement`.
  This states that a finite locally constant sheaf which is a lattice reduction of a lisse
  `ℓ`-adic sheaf has the same compactly supported Euler characteristic.
- `cyclicGaloisCoverCompactEulerTwistReduction` combines that comparison with the lisse twist
  invariance `cyclicGaloisCoverLisseTwist` and proves `CyclicGaloisCoverCompactEulerTwistStatement`.

The proof has no other steps and uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`.
