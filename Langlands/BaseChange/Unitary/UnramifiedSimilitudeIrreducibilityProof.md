# Irreducibility for unramified similitude groups from induced-centre models

This module proves
`Langlands.BaseChange.Unitary.UnramifiedSimilitudeUnitaryPrincipalSeriesIrreducible`
(see [SimilitudeUnitaryIrreducibility](SimilitudeUnitaryIrreducibility.md)) by applying
[`inducedCenterUnitaryPrincipalSeriesIrreducible`](InducedCenterIrreducibilityProof.md)
to four families of models. The theorem
[`unramifiedSimilitudeInducedCenterModels`](UnramifiedSimilitudeInducedCenterModelsProof.md)
provides these models.

For the relative roots of the matrix groups see Tits (1979), §1.15, pp. 40–43.
The proof applies the induced-centre criterion of Li (1992), Corollary 2.6, p. 754,
through the general irreducibility statement. It uses the given models directly,
so no further root calculation enters this specialization.

## Main result

For any unramified similitude datum over a characteristic-zero nonarchimedean local field,
`unramifiedSimilitudeUnitaryPrincipalSeriesIrreducible` proves irreducibility of all unitary
unramified principal series of the base group, the upper group and every standard Levi of
either group.

## Proof

The model statement gives, for each of the four Borel data, a nonarchimedean local field `k`
in the universe of the group and a rational Borel model `M` with induced centre. The first
component of `InducedCenterUnitaryPrincipalSeriesIrreducible M` applied to `M.HasInducedCenter`
is `IrreducibleWithStandardLevis M`, whose first component is the irreducibility of all unitary
unramified principal series of the given Borel data.
