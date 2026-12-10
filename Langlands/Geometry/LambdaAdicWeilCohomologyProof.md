# Frobenius on the cohomology of a proper geometric fibre

`cohomologyFrobenius` proves `CohomologyFrobeniusStatement` for every
`WeilSheafData X₀ D L` in the setting of
[`LambdaAdicWeilSheafInputs`](LambdaAdicWeilSheafInputs.md). The linear equivalence
is the proper comparison `compactCohomologyIsoAdic` followed by the inverse of
`weilCohomologyAdicEquiv`.

The lift lemma `fibreFrobeniusLift_left_eq` writes a lift of the `j`-th Frobenius
power as absolute Frobenius followed by the `j`-th geometric Galois Frobenius.
The lift is proper because it is a morphism between proper schemes over the
geometric point. `WeilSheafData.cohomologyOperator_eq_compactWeilFrobenius` then
uses `ComparisonData.cohomologyEndomorphism`, naturality of proper pullback,
and `WeilSheafData.frobenius` to carry the extended reduction-system operator to
proper pullback followed by the derived Weil structure.

The proper comparison identifies this operation with ordinary derived pullback
followed by the Weil structure in degree zero. The restriction formula for
Frobenius on module sections identifies the resulting operation with transport
by the inverse geometric Galois Frobenius followed by the iterated Weil
structure. Naturality of `gradedHomIsoLinearSections` and application of the
homology and scalar functors give `compactCohomologyIsoAdic_frobenius`.
`weilCohomologyAdicEquiv_frobenius` identifies the same operation with the
`j`-th power on Weil cohomology. The two intertwining identities give the claimed
linear conjugacy in every degree required by the statement.

This is the comparison of the two cohomologies and its application in Joint 5
of the [λ-adic bridge note](../../notes/geometry/lambda-adic-weil-sheaf-bridge.md).
The Frobenius factorization and Weil structure follow the conventions of
Deligne, *La conjecture de Weil. II*, §1.1.14, and *Rapport sur la formule des
traces*, §§1.1–1.2, 1.5 and 1.8.
