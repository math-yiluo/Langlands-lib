# Twisting a representation of a cyclic cover by an automorphism leaves `χ_c` unchanged

`Langlands.Henniart.Laumon.cyclicGaloisCoverCompactEulerTwist` proves
`CyclicGaloisCoverCompactEulerTwistStatement` from
[`TorsionCyclicGaloisCoverSteps`](TorsionCyclicGaloisCoverSteps.md).

## The statement

Let `k` be a finite field, `X` a proper smooth integral curve over `k`, `U ⊆ X` a nonempty open,
and `Λ` a finite field with `ringChar Λ ≠ ringChar k`. Let `Q` be a finite cyclic group whose
order is not divisible by `ringChar Λ`, and `c` a finite étale Galois cover of `U` with group `Q`
(as `ULift Q`) and connected total space. For an automorphism `α` of `Q` and a representation `M`
of `Q` over `Λ` with `M` finite-dimensional,

`χ_c(U_k̄, F_{M ∘ α}) = χ_c(U_k̄, F_M)`,

where `F_M = (c.associatedModuleFunctorOver Λ).obj M` is the finite locally constant sheaf the
cover attaches to `M`, `M ∘ α = Rep.res α.toMonoidHom M` is the twist of `M` by `α`, and `χ_c` is
`torsionCompactEulerCharacteristic Λ (openOver X U).hom`.

Origin: Raynaud does not state this. In the proof of Lemme 2 (Raynaud 1965, §4, formula (4),
p. 136) he reduces Weil's formula for the characters of the group of a Galois cover modulo `ℓ`;
the twist invariance, for compact supports, is derived from it (see the docstring of the
statement in [`TorsionCyclicGaloisCoverSteps`](TorsionCyclicGaloisCoverSteps.md)).

## Proof

`cyclicGaloisCoverCompactEulerTwist : CyclicGaloisCoverCompactEulerTwistStatement.{u}` composes
four results of the Library, all in universe `u`:

1. `cyclicGaloisCoverCompactEulerTwistReduction` (in
   [`CyclicGaloisCoverCompactEulerTwistReduction`](CyclicGaloisCoverCompactEulerTwistReduction.md))
   proves

   `LatticeReductionEulerCharacteristicStatement → CyclicGaloisCoverLisseTwistStatement → CyclicGaloisCoverCompactEulerTwistStatement`.

   Its proof passes to a finite extension `L` of `Λ` over which `X^{|Q|} - 1` splits, with the
   characters of `Q` over `L` lifted to the ring of integers of a finite extension of `ℚ_ℓ`. By
   additivity of `χ_c` it reduces to the sheaves of characters of `Q` over `L`, and it compares
   each of these with a rank-one lisse `ℓ`-adic sheaf of which it is a lattice reduction.
2. `latticeReductionEulerCharacteristicReduction finiteLocallyConstantGenericIso h` (in
   [`LatticeReductionEulerCharacteristicReduction`](LatticeReductionEulerCharacteristicReduction.md))
   gives `LatticeReductionEulerCharacteristicStatement` from
   `h : LatticeReductionModelStatement.{u}` and the uniqueness statement
   `finiteLocallyConstantGenericIso` (in
   [`FiniteLocallyConstantGenericIsoProof`](FiniteLocallyConstantGenericIsoProof.md)). The
   uniqueness statement says that a finite locally constant sheaf on a normal connected curve is
   determined by its generic Galois module.
3. `latticeReductionModelReduction monodromyLatticeEulerCharacteristic` (in
   [`LatticeReductionModelReduction`](LatticeReductionModelReduction.md)) gives
   `LatticeReductionModelStatement`. It applies the reduction to the comparison of compact-support
   Euler characteristics of a lisse `ℓ`-adic sheaf and of the reduction of a monodromy-stable
   lattice, `MonodromyLatticeEulerCharacteristicStatement`, whose proof is
   `monodromyLatticeEulerCharacteristic` (in [`MonodromyLatticeEulerCharacteristic`](MonodromyLatticeEulerCharacteristic.md)).
4. `cyclicGaloisCoverLisseTwist : CyclicGaloisCoverLisseTwistStatement.{u}` (in
   [`CyclicGaloisCoverLisseTwistProof`](CyclicGaloisCoverLisseTwistProof.md)) is the twist
   invariance of `χ_c` for the lisse `ℓ`-adic sheaves the cover attaches to characters of `Q`.

## Sources

- M. Raynaud, *Caractéristique d'Euler-Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki, exposé 286, 1965, §4, Lemme 2 and formula (4), pp. 134–136.
