# Integrality of the Swan conductor of finite inertia over a local field: proof

Module `Langlands.LocalFactor.Ramification.LocalSwanIntegralityProof`, namespace
`Langlands.Ramification.Local`.

This module proves the proposition
`Langlands.Ramification.Local.FiniteInertiaSwanIntegralityStatement` (module
`Langlands.LocalFactor.Ramification.LocalSwanIntegralityStatement`). The theorem is

```lean
theorem Langlands.Ramification.Local.finiteInertiaSwanIntegrality :
    FiniteInertiaSwanIntegralityStatement.{uK, uL, uV}
```

The three universe levels are arbitrary and independent, and the proof adds no hypothesis to the
statement.

## Statement proved

Let `K` be a nonarchimedean local field (`IsNonarchimedeanLocalField K`, of either
characteristic) and `L` a finite extension of `K`, with the Library's finite-level structure
`T = localTopologicalData K L`. Then for every finite-dimensional complex vector space `V` and
every representation `ρ` of the inertia group `inertia T K` on `V`, the Swan conductor
`inertiaSwanConductor T K ρ` is a natural number.

## Proof

By definition (module `Langlands.LocalFactor.Ramification.LocalGalois`),
`inertiaSwanConductor T K ρ` is the Swan expression `Ramification.swanConductor T.Integers
(inertia T K) ρ`, where the inertia group acts on the integer ring `T.Integers` of `L` through
`inertiaIntegerAction T K`. The general theorem
`Langlands.Ramification.exists_nat_swanConductor_of_isDiscreteValuationRing` (module
`Langlands.LocalFactor.Ramification.RingConductorIntegrality`) says that this Swan expression is a
natural number for any finite group acting faithfully on a discrete valuation ring with finite
residue field. Its hypotheses hold here:

- `T.Integers` is the integer ring of the nonarchimedean local field `L`. Mathlib's instances for
  `IsNonarchimedeanLocalField` make it a discrete valuation ring with finite residue field.
- `inertia T K` is a subgroup of `L ≃ₐ[K] L`, which is finite because `L / K` is
  finite-dimensional.
- The action is faithful (`inertiaIntegerAction_faithfulSMul`). `L` is the fraction field of
  `T.Integers`, so an automorphism of `L` is determined by its values on `T.Integers`
  (`IsFractionRing.ringHom_ext`).

The theorem `exists_nat_swanConductor_of_isDiscreteValuationRing` is proved by Deligne's argument:
the degree-zero form of Brauer's theorem, the induction formula for subgroups, and the Hasse–Arf
theorem for characters. It uses only the action of the group on the ring. This is why the result
holds over local fields of positive characteristic as well as over `p`-adic fields.

## Declarations, in order

- `inertiaIntegerAction_faithfulSMul (T : LocalField.TopologicalData K₀ L) (K)`: for any
  local-field realization `T`, the inertia group `inertia T K` acts faithfully on `T.Integers`
  through `inertiaIntegerAction T K`.
- `finiteInertiaSwanIntegrality`: the statement above.

## Relation to the Library

For `p`-adic fields, on the Library's `p`-adic finite-level structure, the corresponding result
is `Langlands.Ramification.Padic.exists_nat_inertiaSwanConductor`
(`Langlands.LocalFactor.Ramification.ArtinExponent`). That proof passes through the fixed field
of inertia and the Galois integrality theorem
`Langlands.Ramification.Padic.finiteGaloisConductorIntegrality`. The proof here makes no Galois
reduction: it applies the integrality theorem for ring actions directly to the inertia group.

## Sources

Serre, *Local Fields* (1979), Chapter VI §2 (literature ID `serre-1979-local-fields`), Theorem 1′
(printed page 99) and Corollary 1′ (pages 100–101). The proof follows Deligne, *Les constantes
des équations fonctionnelles des fonctions L* (1973) (literature ID
`deligne-1973-local-constants`), Proposition 1.5 (printed page 510); see
`RingConductorIntegrality.md`.

The theorem depends at most on `propext`, `Classical.choice` and `Quot.sound`.
